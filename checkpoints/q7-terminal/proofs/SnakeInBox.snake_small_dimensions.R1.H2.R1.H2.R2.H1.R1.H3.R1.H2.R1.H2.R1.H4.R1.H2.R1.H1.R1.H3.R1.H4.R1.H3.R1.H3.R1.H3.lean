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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133852274697) (.fork (leaf 79791760605864921497911300) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 112710479126669) (leaf 25840603766799)) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 44532435656717) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 114908697059465) (.fork (leaf 114909770817679) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715))))) (.fork (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 7822230218758660702340))) (.fork (.fork (leaf 1237015) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301523) (leaf 100615582834835)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 48930482233365) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 88520954929289) (.fork (leaf 119307280507017) (leaf 6789122479188201341064)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590957988797898440714))))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (leaf 102814874558611))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 51129237020685) (leaf 103914386186389)) (.fork (leaf 103914386186381) (leaf 8117288054694580748428))) (.fork (.fork (leaf 1302559) (leaf 52229017165839)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326807) (.fork (leaf 122606218076311) (leaf 122606218043535)))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 88521357598865) (.fork (leaf 88521223381137) (leaf 21442960056323)))))) (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005338427555)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 97318121824421) (leaf 101716168335525)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716705222823)))))) (.fork (.fork (.fork (.fork (leaf 97318121824393) (leaf 101716168335497)) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 101716705222821) (leaf 97318121808009)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907)))) (.fork (.fork (leaf 58827026571307) (leaf 90068884532267569981440010)) (.fork (leaf 102816082665643) (.fork (leaf 102816082649251) (leaf 129205167055019)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964965) (leaf 33538393350181)) (.fork (leaf 59926672416805) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 103915728511147) (leaf 103915460059301)) (.fork (leaf 130304812884139) (.fork (leaf 1433647) (leaf 61026184060943)))))) (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (.fork (leaf 131403519221931) (leaf 131404458762415))))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 62125695688749)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446929)) (.fork (leaf 97318524526761) (.fork (leaf 132503030849709) (leaf 97318524493969))))) (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225610018867) (.fork (leaf 63225878454323) (leaf 63225475784739)))))) (.fork (.fork (.fork (.fork (leaf 63225475784723) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 9002839869819446395028)) (.fork (leaf 1499191) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015777091763) (leaf 135802102669463)) (.fork (leaf 105015642841255) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 66524279136309) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 101717107974313) (leaf 101717107974297)))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614182553) (.fork (leaf 1531963) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 105016045559979)) (.fork (leaf 105016045559963) (.fork (leaf 103916399583387) (leaf 9224227823600260169882)))) (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570810909))) (.fork (.fork (leaf 68723570745373) (leaf 103916399665309)) (.fork (leaf 139100906021045) (.fork (leaf 103916399599773) (leaf 139100906021021))))) (.fork (.fork (.fork (leaf 139100905971869) (leaf 1564735)) (.fork (leaf 35738356244511) (leaf 35738356211743))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 69823216607263) (leaf 105015911309487)))))) (.fork (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 35738356162593) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 5302198343) (leaf 5839069255)) (.fork (leaf 6912811079) (.fork (leaf 4899528711) (leaf 5839118407)))))) (.fork (.fork (.fork (.fork (leaf 6912860231) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 14430036103))))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (leaf 5302231115)) (.fork (leaf 6107537483) (leaf 7181279307))) (.fork (.fork (leaf 6107553867) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))))) (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 51132727140427) (leaf 59928820162635))))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 114912724082885)))) (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 53331750395921))) (.fork (.fork (leaf 62128917192777) (leaf 101553901283135817486237712)) (.fork (leaf 132505178579145) (.fork (leaf 132505178546321) (leaf 8265082710607389065360)))))) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 63228026200147)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076869) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 121510330785989)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134705007206597) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143)))))) (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882073) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048106303450790821912) (leaf 136903762043093)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 1794139) (leaf 52233044189259))))) (.fork (.fork (.fork (leaf 67626341195851) (leaf 122610379350219)) (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 53332555817045) (leaf 68725987057755)))))) (.fork (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053766869)) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701915)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 140202699612375) (.fork (leaf 140202699612319) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 53332555735073)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 63228831637603)) (.fork (leaf 63228697403427) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))) (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 59930430971941) (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 131407143297191)))))) (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 61030211084363))))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (leaf 68726792478821))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129856913489)))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202545)) (.fork (leaf 62129722695761) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 132507192107217)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))) (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576213)))))) (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295513) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))))) (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 140204713140467)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 69827243532351) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))))) (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3178765) (leaf 3457297)) (.fork (leaf 3178773) (.fork (leaf 3277077) (leaf 3326229)))))) (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3244315) (leaf 3277083))))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3522847) (leaf 3326247)))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (.fork (leaf 3391789) (leaf 3440941)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3359035) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497)))))) (.fork (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3227973))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3178833) (.fork (leaf 3342673) (leaf 3277139)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3424599) (leaf 3178841)) (.fork (leaf 3227993) (.fork (leaf 3178845) (leaf 3195229))))) (.fork (.fork (.fork (leaf 3342685) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (.fork (leaf 3490145) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3309923) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3178857) (leaf 3211625)) (.fork (leaf 3309929) (.fork (leaf 3244399) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791)))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495))))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12885426183)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12886007872) (leaf 1695751)) (.fork (leaf 1105999) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))))) (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 647179) (.fork (leaf 1695755) (leaf 1695883)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301640203)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 105562780467216) (leaf 13892714512)) (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096)))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 105563317338136) (leaf 10201194520))))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976)))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 95668115193886) (leaf 98966650126366)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105563719991326) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 98967723868206)) (.fork (leaf 105564793733166) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 105565196386356))) (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 12885549120)))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (leaf 14227767375))) (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (.fork (leaf 15301640271) (leaf 15302516836))))) (.fork (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 3] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 0 [20, 30, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [27, 24, 30] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [30, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [38, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 38] (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [38, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [45, 39, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [60, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),⟨(m.bitC 9 3 (by decide)),(m.bitC 9 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 5 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 42 2 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 5 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 48 4 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,151735020720143,46182978195472,81367350284305,151736094461970,81369497767955,151738241945620,327691245096981,362875617185814,433244361363479,362876690927640,433245435105305,362878838411290,433247582588955,50583172648990,59379265671199,59379802542112,332092513292321,464033908625442,340889143185443,464034445496356,464035519238181,85771840229414,94567933251623,94568470122536,367281180872745,376077273894954,376077810765867,499223113076780,499224186818605,21208797230,23356280879,27651248176,19596021809,23356477490,27651444787,23354118196,27649085493,57720213559,62015180856,53959954489,62015639610,57718050875,62013018172,230917039886398,160547220000831,230919187501120,178140479787073,230921334984770,230917037920323,459649822396484,477242008440901,442056560644167,477244156055624,459649820430409,512430675628106,477242006474827,512426378563660,21208928333,24430153806,28725121103,24430219344,398961164933269543421546578,55572861011,58794086484,63089053781,55033827414,63089119319,63089512536,63086891097,34536232497912903700571,204530908565596,239715280654429,204529834561630,169343313154143,239718501879904,204529832726625,459650896138338,521224621297763,486039175204964,521223547293797,450852653797478,521227842523239,521223545458792,21745864810,25503961196,29798928494,21206896752,56109797490,59867893876,64162861174,55570829432,408630210234900743977504889,32174977212080062009466,208931102888059,195736424386684,477245766996093,490440443531390,543217001664639,477245765030016,490439906529409,472846644777090,490439904563331,543216462696580,208932176760965,270505364787334,490441517404295,486042933760136,486042931925129,490440980271242,490440978436235,427975384820241810414702732,34536448719079703908493,244119770468494,230925091967119,512434434576528,525629111111825,543221297156242,512434432610451,525628574109844,543222907768981,525628572143766,244120844341399,239722258862232,525630184984729,521231601340570,552018464051355,521231599505564,525629647851677,525629646016670,516831405510815,31947657376,33021399201,31408623778,33021464739,31947067556,31946543269,31945494694,33020809383,33020285096,33019236521,26577834154,26576785579,22281818284,3664450022650534889795930886317,66311590062,67385331887,65774129328,65773605041,65772556466,67385397427,66311000244,66310475957,66309427382,67384742071,67384217784,67383169209,60941766842,60940718267,56645750972,302267762492004626020765885,274910391472318,266113224183999,266113223659712,266113222611137,274909317206210,274909316681923,274909315633348,257312835670213,257312834621638,257308539654343,556419732115656,547622564827337,547622564303050,547622563254475,556418657325260,538822176313549,538822175264974,538817880297679,279308438048976,266113761120465,266113760596178,266113759547603,279307900653780,279307900129493,560817778692310,547623101763799,547623101239512,547623100190937,560817241297114,560817240772827,560817239724252,543220758712541,543216463745246,279309511921887,274910928015584,274910927491297,274910926442722,279308974526691,279308974002404,560818852565221,556420267086054,560818315170023,560818314645736,560818313597161,552017925607658,552013630640363,2317670402008590994683928187118,3723878398533908715133967536368,295012731564574974149791986,164844231220559118622442062485594804479,3367337155829698736959615799552,311907879299243541086212354,23909610725211147211011,2416152837,4026765575,6174249224,10469216521,36780085515,38390698253,40538181903,44833149201,3490025747,4026896661,7248122135,11543089433,37853958427,38390829341,41612054815,45907022113,120960507810082,129756600832291,116561923903780,116561923379493,402469848453414,411265941475623,411266478346536,402469311058217,402469310533930,411265404080427,411265403556140,391704363136410020340699437,391706724319651455163306286,31289353326164871090479,33650536567599693697328,394124871286943072905269553,33945864629959086248242,200133935993139,472847183614260,481643276636469,468448598135094,481643813507383,472846644646200,481642737668409,226526510551354,222127925072187,508035851194684,516831944216893,503637265715518,508035312226623,516831405248832,25962752060549764190503219527389506,25962752079892577304348280902127940,25962752060549764298616001279267141,2357267556681259372349974155590,110874169673,3050428136091370625695794991434,37635807919851809476940,2079965361398734984301899256142,111947714895,86177911121,110876397906,3050432971794649084212494340435,139587144321126226558567657786004550357399794487636,295010370093067964573847893,20203726429766389912307142815322459,114094936412,4209126706414113260082641113437,461828554846805744978694495,461828554846755158853521761,473913975381508598435877218,494455678061052546466845028,2297839181240535331792960917861,3644784427818549221701916823910,3723878398829110705291095970151,2535592586705838546639310328168,295012731600610359648588138,4100197654363700845708936089963,2139382855178826834701491671404,113021456749,82956423534,116243075439,301056917940763964056211825,2416744296976998214624686018931,2060145021258005580073207730548,291385511383846930658562424,36750364204313750999418,461828554846805749273661820,85080409585223917500413821525277938045,278084965896596592349352319,3268312835528038054057002471809,291386101679666085457367427,3060342529211794655077981491588,102823137670,30830500685095895032031022117589385,2416750342639168027681126224266,102286266763,113023685004,110874038669,297423793991242605182685583,309521760167592166357209488,308311653576219430940381586,28042366043830084112788,229723062631056051436032405,229722914804901882626871702,30550979072081988686234,102284431771,3773395991840173693419877044636,696981374102783336584288512231770890441117,30551231273664879989152,110337495457,478750269027835068952154530,484784271504135513069195684,102285480358,3819501137640591784,3070237586602510439716137669033,232141652212086051597980074,696981373615926277934134157719443315626412,295004909280271238586569135,301050571450086497807700400,232141652212086035491459505,308304126367774272855937458,2525627403204806843238224007603,2198811231504886504404969623988,162185370026511246986551563982979010997,113022505398,37783417958417406103992,3783299521305122794240196153785,470287788290532664729211328,105505984961,8600633083084023788327799076557251,470277161668759962972721604,67797605706495997883648211980384342472,309522645683378482124132809,301055294375075096216506828,2139382857244862184151906390477,102283776462,1881890116753464537387530392020,309522645683402684265075157,1881890119114936044387171766742,83086648552810605844948581005076337112,27009186215327559356889,3723877189608053071708579172827,70456386216624327301416111297609929180,102823268829,461828407236833154376339935,3763492480381354750471275680226,308312980858972846821282276,309522645521242297663721959,10304702164991478401066422056653288,111948763625,302259497323744320362975722,301056475002715806500065772,309522645683343297752044013,309522645611327497235796463,2535602259293131206185198064112,10304702166201142054406405964435956,3050424501049752422387882791413,37783526058004213338615,102286004729,3773395998924588214412358717946,111950074363,4129922732009881355041239863804,3793203041324257920268678074877,102284038654,309522645737421677652578815]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 72020615568884412307214666115635653471596174088846621103203648877256322869453922169002892612224238949477718698525438274493121487695565896645208126805291511133412615001227392770159001632747893618858630655906785244699038696071153377762516567149099361980993016086790555286171158520118897543490352831127777409313586060249892667815468829407142418920309410557978264447702182152564259077251803959975024520871919713716125723850348501826613582431344668222489990624131812144886546990568381459695607202471950015474993263735758436510703332806242491988557967815702803741936364290831842303355784386960189396143092307981358310769208021498802365294960424625448611746103858693607363741427952439179065588730756271870056277414826249514846357263422994548218484325460870153559697375061982863078976766203251452782855337959205938207745958455107979904900890795364666701034356229986416086902825686628958875569199107977314739022012928566525549223271195652839997907699940219116223612709665935415265127329447703375134660267498601882929957143571060158359879037679121383254936261503525217934003175919266524217152332095287845975882943096219654220290716695254968226363441061196211290808942968287723941046370003676847874456527946322044974776177944584395019993381124987517095016529393868259407322943420250490586439942041838362818438082621334977539247320715118150128849687978456386864244114345340291520078127434517318648191861096632100881782713092520447514825171897398476618528248376470546784666547435447894456459035767554387504389103824840364010204946798881665160374077398685833393858105917737284762977826832070289421385686801686325014231842463308171739746072264059044281146264601148341359934381467636494025228179654260044647817324614771067619608105366115602915340490173266103108500939980474910477110276115524819714032155373272731925674640288697145854462842234926007603106063908350351535701924547977847303387402022505659646955958507106936878335570909370211379263221784953765988863413516848340796543478795224735372051953369347021787747357973913051071655966124211835364783232859909818048312524091121927338048033907335095837669223955277256366619091848650575200518808299943077318285976928211138606578165110506337697549284216055176094659946844576800008849302028621234468615526439318955907074255324097443293042938837856802017650866343335509526290680670738661532463638464737341695241854772754067772169780013512287567987559392106510572774534470183484162395212714877089336499353535117866566197597264093859175518149627554261714802472091941807227389342084486295069773719895326903117824163250121129148958400386109593864118144361731981940722291197254980062242039338430319650697024335886653037557088587844574326722569206493186917786495433973539709935859389908408401197587465629692513926614047756355490304574809887463066225789759022825462401292765549869001440485551716534478309831264199970062951960734258147024701181390643937938872071330795581347045983618115803006390565408911176174396206437807227062562401263750872211417600563773016031283492414274127899490011263609002972641028388991620275791326055663554637888957441487175253985741317923304132150334421542584141241618070482115585241660203012978700025698031420156313610732513444484035720350063432995144446533481463732789617581619294124902971896115615119451661671024487358634181116763036077999439222314049252199364779139457497978006973153198223054219010119246865321183515025367595232681614762250184892987620091623043375969221839764792663304119816578262409514981939840791074218980318656404031668438075015866458463613936519673135762467463768024546933793448724639598413854828361209978860974944097776380680260859691902912531398599981905629845659221822941976759624919520485447606291135439494093380354253017847378736007406385777393321337203202540865102004087446820622382305467030883121266885013423440018380448772829218107240855306090450427879782438425985303503362204792445972259646485803711677671639450148864702797206710314024758743648575822573615185897623084170613774971945725080138685827298433354266041695670859877968285161415865014835810025096195211050569442128068175253666319099571195147032558657286986203469755071465866141874300077038411649789703734442415455752426840900665498884348209431375227335579799279865846383041440313832319372659654014128300063569201897664153975863905020397812833265870442492963093618697911591717164798506780100185510211047572460802775113137614683533946938867351281467394)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2139382855178826834700954407424,2535602259293131203978389131777,3525797111177821447951515521538,37634727005355653272067,114095002116,295012731672674566863458821,3723878399419406515654096589318,2357267556681259363553881133575,1881880445346907620353327534600,15416443854578416448524870759256585,299841498110505285383361034,299841498110505284307390987,2139382855178826834700954800652,2515715418195150098764623778319,2218609808767145331504047919633,2377066133794935306396789117460,2466266734841771506305476989464,302259054529800367040696857,1733320387077744279796490441243,2535609513438380752900200043037,297430878405763610013012510,3050428136091370625695795515935,302259054439728373148127776,3773381483992360453135567819297,2357267557714277038278685790756,2535609513438380695726400180773,2535609513438380695724521132582,24339961177118580650671964993720871,24339961183164980636176186984206888,2436495720376259463441191572009,2466273982050450724810612576810,36749283289814641971757,308303240906033336071000622,37634654943360616010288,1733320387077744297390018794033,2535609513438380711117683921458,309521760131528172617110068,295011697718145550341771829,696981374102783336584288512231770889916983,2495908377567178661045159596601,37192671561568915329595,3763492480381408740881655829052,302266581756288516842918461,37192960000856571286080,37488324078818037895749,37193104116044647141962,3525793483219698919142050632267,29856974740725743986936139547644492,3723878398533908730519077163598,30830530399284500837764638853993039,5397395638355251557166957296275062692178432592,3179170265135377921183987667537,308312391481982579375968850,4120019211105230444888229417555,301058836456188620449813081,2357267557714295065874019062362,250274653576205597506572906,24989077542822864908519858592584303,3773395991840173693417729036912,696981374102783336584288512231768742433393,70456386216624323759461067773664432757,30551177281039104840311,20771604150627746259298544686633596,372358007887384040822149758,43204940494870398008804077117526119040,2535602259293131199580342620801,115170382469,94768239238,2436495720376259463445487063687,297423351269384840449135241,461828554846790351815905931,3050356800613450082208637424269,30992789678531565930422283925426869,3783298311641415349487571767990,30992789678531565876414272769594039,30830520495764186554687255288386233,116242420410,1938453072505124126963317885601132298506940,30506011840789780536677421177148094,4129908215306549972306515071684,479948568225676996370371270,301058541254246842370396873,309515561052550556100367081,3733781910583041524623105069816,30506011848043778176238361639555841,139217264493418869871803058809187071938877121893148,93545338343163701619092791768044886625228269458250,297423793991242607867564876,101210690385,766329623758188945657446976888260906305716961125241718,1677082991392825034818968873553816969843581,766338758901729269648097107197118268600499434490860487,479958604479581744309408713,70457359891139638563532955323616924621,76740511726170566685478748403331434632718422845995726985466841,110873777114,3179163011875464010202855445468,345608540014300038913857444475763579064204832891968386367434396244877762565099,421294166015667985124794366027411000178993148533755816103143019519]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 219339326147794006123595609810909560909284206709139530777304638412367768797580585959166998572641872573796802590713717056779653395668864026975843297717159241875521006891657752630813354014088132463115247827574247784100698844209886202833653674836156384046751897749105683013080026401122851654304953952914952783730912447333175891308843509168587658283292738999002306041782768462739342148299277454460841653147529834689538501690995222261843628104295838933714095942964243728575187627110222890664710667993083816705181316621181727387754816161558794824107614019382375906137633270856549022056752872023100005678220572495086482539757315202578292063476394735984468831510109489252941302701258338879478706731098056084299789039479916758895541687020596983437471662537027390615578016343390501757676146144767075859311955574760967872874751443039587784303518088428200667940150642775300149039714645689284303015810962792951315761125870276464442741418672651710053729462079064819811300781136518054948370469656507699252252326172984417528222266097227566762582620882223504732737830235083403893807742847538143775760139870141785054100197525162268964123553842104652138448092596798489654461768266672768644002018676997655400103749793651031384605091786803967580768954405517354974615701163241545582325518413203475807654908332500523993128402249144869431966406676790219209521158140010594232059925743473191010077837111749969745631615344455742551332211571647284052596624761571443099124077716359956909394112921203249041776237624619183413727669727101003144105543168980701853254854810364457345448654340695793436027071968004783593947984159084183756822917344193300749057896801978509548838505283081881269863615047131412773365064331080090904799850636674187597238308930904994558411188875449960890815404330520791587323060573847268066663103176313796386731119946972438091255425928754395788791144685096018401784633394451453163050309078596916146627395542611944545172749654661503302022897214469749697662032006718936561224900446993086877556360147664396103039765527500658037769021938241540945496267071071151980055761986154369815658532122721957928994660478921209205679880426950860028407222538417872263380450525723317133738145702820094759927756108218018201210194372894006078715033966211781461626174768353388653651149160407015519739906248079209226765004754491859436688868580954207252827212711432392486107447996049115073192396651262407265212734432925299181202084246141920248287797437106230259383600837152653015318453141338904088785342232578762833964063086755856837820165750171902238022076832093214410792125758208591251046651970473757590413909009691687332565796796397659577112547495901624500998335807508732060784084060889785707172297394604706088489957931514428304967647321884063518489518927194125498379116088283514165098216260541357208040884284110300554586687014966375040208867418239121929128392468712137582653506874533701963477904194845001395274009775063146723624070017255465839049281533620048265356377777696032220871531025567198107825914436133324080278934153996023066739320986471562686432619611644227363217830243093643200581658242742192982476912018534847310087687194204998827539992912870332086508832031769106)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696975387951878086046353748768250269406323,309520579431803470082249910,115168023735,30830520495764186410572067213317306,116242683067,3773381483992360453135567295676,2832560357779561272978568680640,1938453072505124126963317885607733932201153,696982703574227489305465605738508566009026,30830530399284500837764636974945476,308312981777792938081490117,24502240263406274219370601326875846,4248764971648702732978275488967,3773395996563116707417011786952,3783299521304960605267365434570,114097165515,37635771961429442106573,253228318989209752806616308309103350996,696981374102783355927101626065835537732821,1257898213499594034883698889947,3723877189608053071699988223196,101209380061,3723878398533908688737902826720,459410555597551108461860067,3763492480676610742045980366052,2436495720376259463445486867685,115169989862,3773381488715303467134850045160,696981374102783336583550534367036677166313,5709671416650001142840271284790201343992960235,3060318349957280364977865233645,25962752021863695313052498836362479,577186692633903738565231746518846430975216,301050571432061101766022386,25962752060549764298616000473765108,25962752060549764298615999131784437,102821303542,696982703330828645146361929322973008729338,3763492480381408725488492254460,213351479155282403686396023352931915012,30506011840789780536712618435155205,25962752096817538850997489246409991,111947453704,162184964378319173067663356096038966539,162184964378319173067609205144074097932,3763492480381408776077034001677,36749337333016075900176,1393945465239428713162252606867630932268306,2079965361398698948907810526483,3050424501787622185336264856852,80427948944520380696730340090217370902,114094019863,113020540184,110873253145,3179143669062061910572315120923,251477971261320859529286940,571742174032912832430850755511723606807837,2535602258997712979467032630558,461828554846790343225611551,2416716485041508486718147040544,1822468994867658184605565195553,4169536812676645655884194387235,372366714822651027402134820,372367305118461386107786533,2466199027616526871086307972391,116241765672,5397335743342004957008384139956039195459458345,4209126706414113260084252513578,36749283289818937464109,67797605706496000835523644320311874866,421298585929104971707521358797626440209730592401930445038862898485,34831632655246777521463,3050424501049698372594478257465,111949288762,285340734711801393967174972,696981374102783355927101626065837685216574,83086648750900355681845256572353123648,287123632921345234632269049637967238467,680645824944624516937202231289189549872460,84416120135595684984141948115236296018,489630011036498777707058516,84415795448678549124482310457865508182,3723878399124258614864468776281,32470161148251430589787,9220223581589710578770566136371729792775702976441353770337,30992789678531565876407676504610146,84415795448678549124518348053125010787,454574999821002989960435045,37192743583977506772330,3783299521304906568672933287275,26043881735241000870702729293337970,85080896283817780883480220993607144819,30992789678531565930450872033056116,696981374102783361978372380764608531010934,116241962359,3763492480381354750475570648440,277154422952952319776017004200585205117,114096772478,2436495720376259463439580763519,23909826915584906827137,28337117550869238257027,302267467254038449236809093,29856974733472189105270564448540038,33649779844097590302088,35420667275173707650442,36601258895891119216012,20284846164662158320711406885868943,5397335738024768376079646152432002429725316496,23909718829193849738642,696982703574168056086794538922665426523540,5709671412661668118378207550603078585323885973,34684040540910610683289,421300192842632292640017621665319553131587266496592657406720644508,33059484033738884519326,3773371812585659403318149387679,32321614270791040505250,46773628239752292384026725968242051041035694511527,256314707179050564649096616,83086648750900355681845256565642007978,696970071039894946381681397786508253992363,25962752079892577412450068075025836,2436488466673677744489534002605,37191554706249824998831,34240472037204135482801,102822352307,3773395996563116707419159270836,3763492480676610709047746139573,32026394321216353146295,37486702611429177890233,301050571432061103376733626,470287197922664710911759804,459410703171527897864082878,33060384698677232178624,3773396000105323967916474635713,255111390304730589168866754,5709671416650001142840272022768066078206072259,6277847115115976994404591917022302619470203060850999596484,766333278270649176434262162534889587058132878657754565,766340585778863062842802826530541348768477325863327174,6277862084547166449333687747854933964113821842860301260231,6277862084181568032548976712072597398752024604331258320328,6277820180006622480900505976021073757485285029433386112457,766338759927656110901382509386316051815980545793758666,766340952180112107255759814913565126240510029692573131,766331816768990064801405027218563468992623467925247436,766329624471954365426045385964315724324324521339688397,6277823170969500238467589409241651482327186824546124993998,6277847116212326267981001258413950705908180867344909112783,766340585778863062844587708288642080802176666999100880,766329623847457267312401677291088706451454058617542097,6277790242971700486103033486268521552679125727025739240914,51428123596964925761713517447213313629453167318048236528637395,766335836299960592841284624548061617942436533723633110,6277847115115976994418549054386771358353834183099720046040,3763492480381408751883483223514,20203716526246517828588604154877403,85080409446555291025279223808734008796,34535439789602838222301,31583672463447323907550,29517529023204852635103,36750039967126250624480,406215605132538870822868449,340930363831955191593768418,360275538129070279925765603,442483380261475680100226532,336094070185619924984600037,336094070185633119124133350,319167042423459685991585255,423138205676134613663028712,51428123617915551732846566261792400691025670537296875980494314,285340291935918021595534827,253902021312832249476519404,282918750245189330402219501,454574999821002981101966830,253902021276796855387788783,308303240906033340366493168,1901697158710340250883289224689,279289906697023172663088626,51427927413588990600278260409806566105059791563517807459472894,1257898213499540007081870235135]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2041201692098832915806421225066216933992273212386657423306462347598836894755833040271995472169764925277629750326832011715326226673052208578032180600189473584892348346664561347286761268569679983310266761766803423855633873532213509593485441191898558099269502066281541993664250630726414242164471212454092548059623434933185994285271667057744072145095508066904508332866382110207908311888600498958521873261966937184008085607177988901212177039680144259432648981328593496311689980204979859412428217569924595213738659751498926329500226964308867429677794250416441432032981011814053293009589689592556271280280456075689699870608414852370629241006573945223699758544902251714905271526829268709575829695802897566589924092076685222956160555023683304277581352613890802647521041514689638724489900176670808506831446686538959043138962766393165982462025318429423244314934847465472656222580247882027775485218756111076825066740106283233161235282968418777214905308167944193033872419916870671885953428695219717728376253529918699102865815322790953016458522342086666341971643283185378937195306817055041696599277163784508772936386712167712832820375805780681713743848117471139595700742712216506955046864322272750788338438357115876242378997302974090943393349987497012376178043750930835250971741490029090428805310784197997213585233485279352355206438823002905496871017675482579725720411474314620247376302762613725363167560762618594922597422928560353791356255833940810248312686837522560835663798862429325788239090194695993573773633248268146070143511544676289132992078161522755192123615458673195812165340128013484899063391492502680325930096555117547847378534438006572010255971909273269484086912616504315548795454565487814804977413930132004800574686940458346478147522408627784660283663019352677713646846328615031759286238255194780938656651713176063185799583492906435916292203428834277259534091511247760856497921463866027556452138223439062659581359888696076749360729517665840989271782623978241212439779696775715152651024921893301001124666671539938780722252232752014757644286161892341540274514566592755112960957323928125696783685243214729567944530532007161171864926341855258881783152214853840952917922543648943128654260869749315549068674973490627267626196286416489498018630112392979431959060485753706459696403728454486029005420925078927301986553183472396087337851292279052895406059869636519378255506327397005920037433249805865662336589368258125899754429770568701695221636839868739585455824003065950457618083374081103264292511941666991112812784771017698070017381116551842353524254600941875080621836858187650776219507689661667682357565477736658375216238996220149064709798233246611181345655901639734420924253988462499095411455930975772470753581988462475819252499805533898174414068703438567266567504503320430620970651623522621828259726811988508221385838588001356111771483477427174680979698974278155098170061603006902702612741942236917140121066007677217280399580996338884362381558948811450456640020859184214069632120694486586764291618826878305259415957148225589094142993388711066163147696436045426281620488190985742463969702864985458219209074399144512895829426500689135751857238875486689047416279290045905278501267117155553270155076157046412543256844190717085776654192575165662186777364746269646371276735229969505195407890196144629600676756098440232474141275172746833048037371631131775309918142556302630958280467808317268509045549696408245839259358781047345302285204513845917670645646956991856974467935728118008192986133525103901758300346194724848)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1257898213499503969488221246976,3763491271455336935668464653825,3723878398533908715125376587266,3763492480381408787059264886275,3783298311641415378067088446980,8600633083084024328786146398639621,30911660032861337989466484223645190,35049271596843900279592537636476423,696981374102595161235098419262847787505160,493256788495342665231177225,493257378863210619048629770,483583611051007752809289227,488421675800973269150012940,4090301396164705704361229620750,113023030799,4169524719433412293938318611985,105506575890,475112864947218479671547412,475123491568991181428037142,106579531287,106580186648,484794307758040261008234010,489619974782594029768021532,109799249437,109799183902,109799904799,766333278270649176434262162534889587058132883221157408,766333278270649176434262162534889587058132881073673761,766333278270649176434262162534889587058132877315577378,766333278270649176434262162534889587058146077897561635,766333278270649176434262162534889587058132853692143140,766333278270649176434262162534889587058132879463061029,766333278270649176434262162534889587058132879999931942,766333278270649176434262162534889587094188069056058919,766333278270649176434262162534889587058132853692012072,766333278270649176434262162534889587058132877852448297,6277802215593158053349475635485815497180242598144232068650,6277802215593158053349475635485815497918310519476487362091,6277862082354244905633870723077126499794165066639775012397,6277820178179299353985399987025602858527425491738144708144,6277856096043538398255517760784051693898916555939542111793,766333278270649176434262162534889587058132858793530930,30255578934535570724403,34682797512225863112244,93546096568499786883982809732103194909900329621047,93546096568499786883982803685850765315282203743802,93546096568499786883982809732103176866914517816893,37783417951811477476927,51428148119888562336933687389520724808637144720143731037476419,1198451700629332496592531134023,19797969280834683930489893802907210,2416677798529620899475105158732,276876482852898319552910925,19797969280834683930549271726265935,6277790242970942146429414155353800403846922179591957550672,35420883269812655396434,4169536812676645587701587547731,421298184071967322734205063067760587874792905075583646384694662740,6277772272346318882026186156649594576877326166751966565977,1733320387077744306186111587932,291385954105665107338073693,766331816768990064801405027218563468992645464331818593,6277772279653960884043586859035214348802307469249055463011,2060145022143449308805405611620,3819512132756706920,2416735833167861145145346496105,2416739461273719756116578145903,34240472021809630516850,766333278270572945208460488882456335618115282794878579,26043881732822558899625518589286004,308312981777792936201655925,34240327906621554660983,3451258266460962935383248288883221777465914248937257947603768697165432,25680461966938727683706,270825064199759061132023420,3773396000105323926129932506749,85080734133505068915752721102109677185,6277823172431001875801150783436906146789277458326107887235,37192960029468036306565,286545674791597047582168711,249913038346299138246847887147439756938,167502525477800362327216208234809529997,302267467019816075650635409,2416739461273719753907621893780,162184639830051325739460439622682810005,421300393881542295753703242691447421895557373268839777088847648406,3451274723917580842737424072608817977213455342902570372072538327389848,3724005336778040008708385937049,2436525944407211570107343935130,34978161647371867461275,2416739461273719729718365951644,388084079814264776556418717,3451284599154807880784126189282424493415881099020077658458525093238431,2436488466673677744489534297760,1980915648342037964773268788897,290175256731989884867221157,169497016617535866885980766130150708903,166173297343346817027320409715485775528,160190797717480926928280161294508758700,696981374102783355927101626065837685741229,308312391481967185406957230,19797929666752836502499743209002673,3763492480381300689674970961586,277154422952952319775224271699651991221,250569863037254002317148130494045099702,309522645611320888086337207,91546621626,253227345304788505297110627480798631613,3723878398533656513547049146047,277153449228916991009379161167478527681,20771544701697615231096797038843586,10304702164988674459872449950357188,304682365432396758633715397,460609592719251970575701703,24989077562165678022353925388539594,299846662153940440689710795,51427510455061044281558520982957466128526674705671205802120910,766329623089150254153587236758602139909757286179313361,37191933081186291554003,549962108708018707482251286044621739857620,2079965362136568718453262358229,30992789678531565876379088396981974,34535493832798366832343,36306615475246240863961,95841588954,3060328028448395935792596391643,37783526057994817869535,2535605884888971500864774477536,2292346735076584550212145894468149568476898,26043881727984345999176293940336358,2535591377779136125314677610215,19148892559436573398894741836928744,317309547632615659758158690172641915485339541842368237,3050424501049698372588841572079,593522905270037535316515603550956085778160,2535588958451757370159563675379,483583020178604684298753780,2535588957861461559800857892597,2832520458062155433599218325239,2535588952401153170626883098360,85080734113691976573800178541722212091,696981374021624002115110838920198847862531,26043881727981984815934859117729545,19148892559436573344743789872060174,183443280986085054783424260130090391312,3451269787805790509755237104963812420329809877527340840651245951031065,4040787420632753455921579235099,1125473186273193690495435806302118689965776031868655391,2287986436843855914930518726432,9612937585880030404177053209725538007038655396531092526887,117291216067217618419757989511375169434893341103931,51428197159745504179291516798752907128191891411758843596019518,380168002392596665094567311982422365111180523290695493,957903259762344125062018784144733328429702755017267015,1897365581583032712189817643293494032504479113976141433964205263841478752591058763,170161630486613643551373873888166385484,2069121502376488532258625379062502541662061,25962752079892577412450068075026286,421296978868407176573046135848550635516008024255303707416640001910,1812557013401037635675843237751,1812557014286535394409430161272,31878856388623303710587,766332913118279969447203232046110439195210329810704253,4107742508908418942,2436553755900015493231129433983,1822468997229237788991648176000,6277823172796689522793232979374240679712845321419319842701,32128574880383984559869841889367953,2297837972314715717163786213266,11419277493768641373424431439905209921667864469,10705354159050819778093612393343774894745720732,3451269786801159882189984518092335526886587857453780122097630825584542,421297581396625962181394594493027551719932359191700636605410088864,231610463506363307629807856010117530029745249848287365400055150345467812386725,213351398025643981552613971003437979591,85080896432399607344587011642351163337,691536856150918708141710012686691271153624,19428586275174334837410722454191623946672221152707484153291702552170347595320309815263,159656302002637937630601464783140217764668121630533064693535854583096420861554891209218047]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4056986065182556207594749385169354733740364675070481976069243021843698041034735695518865158748719491483466475056137468111195681146829985016624297785118279332036087447190091791341569881748668352648926859501594274625108506852346539700274654594007331158492385919182499295565058998438001115649735014567410950081023368880693743902496807902117195754101064428137470066613209956204276990554299177614817364075189073573781909946156561901989451310568738808904581344939903520287650103231635300168763763618003486070884691121102307378547939833998620356503268924217754979762965294650254922399872182895533644758075950045604920235293206476808932629097013907360000400912080690520750106379572374642713507694841777966681097609485436884467396114159485570001152420701198472770378258773015859672071361414587373237187222052434904297747707344718790328274453673380875622859582147017768330604243648725410042609738552055424930262610926663402091592783297850454148789867392425351711668307164055117606804813160498178868060227892683814834141950580292990161564305773723119315169515331300093032864399620132974333848415098126111754260284252355521804014557529816457751929662910693178435962592461192237756560766111070068818839483935865297199891263756569303989091165567659217311984737723907446912661839597933063010201641470145069186811001520254711262944244596251734810485099308084392182593972954260089312458957243820562880812092205134617941296434092103169388275721573388157859420496459045537358237052379851760115773668719121396659932369530732133789930783068395879338267884108034405402940010575768647422179732012328783569616119497470763028072375869521759474254580725253637940713350888522143653205788201512010935952986803895430190805825977219550084416105346705362675618977329347953031458090831922104744145606446843347114100210969574304872827793441723626568421019761727073733022361316916838277836412513936524977927422009137564024427550469616803617082267916273014215876553161497160581696714956363472680045497150281681644243325903752881542385522929689773847897450174440357451930218052158827731368795714139314511742880623416795302879266240877285773775279311263879386902072627059140083707223867392080436347453887448167471003100511914098323371860391512440554171837681864865773942290465383595645129959476443419767216310180446582187680319933157130152587522445541313668641887558126343194746180904479056485851341781943084537060326012729649721930371047680465529942499470899671923286200375977979212906434516483525607167324869850137816372850319809004848747948873064202254614685642308845081199387698265858372896755429827782166225686599698083066751675999017986948955371425181704922278928061175688467646265485478537687145047319618303222178985803919061669339754338209787430984685417116452347856013836890432856052264004894781627957351724956650892759986333402829805986257305869697064479119355238223200060556987545096973809793294630894758753143905540604388447131234515477046516545063742269921938618535006840364854134748632011648825164630015257942567726051717639119807202769765348852561500877648326433773710711020644795054164985656683676016578234889488797854040306416575814143043946465522022428943496447092168032487766146621419388831601231121086310167212320044748846224623346064563008594431512174616686078609350925787008858117523429451253087462806572063084960658346214106197650566474359013672736533640627656995968862666977074351702500685803369542402043904264890231624583556483044623599941500359177337956760279079495713317915062914234185955696890475455367493989772743941219382690286690980423682002)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3763492480381354743863736440852,7847143503971472795581311260192698405868931978357143214170,85080734133499023252970383310096603228,766329624471954350804294023603118904259319736447703142,51427927431550480347660267403020198078697339317134514302916724,159656302002637937630614944756473793084565455138076561216105927567304123776343486189967509,25962752079892577412450068075026582,2371653598043580233245612191898144953049662710556991409475375540550717983094184090,154205295978110067628972771087208683676,528258390753972899834599631831744753721329494688793443779084261563,28272761651909597158258274459090946979546788950727546539984928586916600060,309520135791156390482876669,290413121552095766092218138519397256524039756418064305155660449887441816819987,1897352917154556203726765232846037688241894392645393839619301303660669298642229537,1393956766192807800893858451092503752317219,35340392560416165489638033388527407542611102887432929390757198103825062189,22828256839281912236356711743210727457062833940700954236334747757183399645706390608184,28272977346292474692628666845005592122291278566440075937186257288840091966,766329624070442935909069576777998523626838462117091647,6277772275269455972050878104424165895282682626011561367872,1303830354902873486394105089822682321124688010131980640385797791288346097825225986355743398223,1897365582024744430659558450709277760985548451972273712491721767643678677062883769,117296925749523303594671346296208813093126055565758,28272990844371782991481468020301920945049327109967664042794017377907808707,957901795807325358547257487773990633826614812850756044,528232677023208435140113165495954116337145169277088221917939440102,1742413221485042697621715387905551719438824,6277856097505039877684103258897563343217447436635541051895,754358829802170894176535126738114659455413446026992127]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 906082470007473528706839660187184037007723710063969866039252433923273559395270806891664615993366961024611839870919697183887951091570274465760689673390266487929691773646358074696085877795134149835374233239201496440108488254197542465465878952312381600175031790782785740605865727589324918591292232161879695487288311030598454215321293817014889791903842155322156625475868230351066378790192070274325162549538703416647577508881190114310837828976978811122104160992531391414328689854751814685187083603753480823680759340131393317344302940620855491871635552504695450726615274250569989571668220348113069844553045825623583702471030800815660434051677432552620698624992552516746206233093660813839345559085876973681152682988242104600920164183274119486084365770351395131828781040019485662568037245349598780560019145210076139058473153092143922579844726419401163371615189607676782401427605795489371478421571522189183666450833451275157509549641330809019135358213366644977224875095857612242858264083415349452137519845402112978343788076181088798726924950574796064978195045498829950314232460291043040937427383046402605400554961477957967552700299438076330181308786386029110396041622116504316290028047382477409337512343522786192916420113810937084600046198762044825659449509418029874662875231486563295484137492357163194226033347316142211583788700239579859073809355022614209383011980067319998516733908132704946649281735221707739306271353872170474890524002226088127004205063794966425017256969089554749012419873488702121807481836182042519456843136378753899036072988843770484678965248353854280129445192639272028437314713299866630133411148084375513141432206843590787278995862144590397238795986751224626333823225080404807203943956138999236505130962035994564417684167729744499489255652071635628110263979251364304637830762103172278232180108373188152431469275242631530517174800776772446628527685277433042163592674747671487861688547785461766342065514169880393539463112984581313459120788029986055772293680569381201396740457242881851563171138793387211592504643383387199719719860893388640496773280138346106254149821842795008808511195931788054070785446603505680706696028090500880230387710321436826011154272874082852943089058709512727621054023621140939347001385549522915869163413185044259629148282042138988289756963637821106525974837828962257915577557386647377938803769684301842833666763901686981632249463954397442318002216270411661645937673024975733939184862620097873306229413051595804911063787448771237970080513035640226736457366485061046833161019851729015124753686428452166635444144245570585259492844831453224107426228016528966629145629024893695295554721451376343147942942636101006712268303502190300081784934469495370630158992315556251640801417777770070508378374367180067984187796229034026726550229650091045381788605573633294655365530240385614571261866040629040767563541442750925803158003581)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51427853829844265804845988029118967646503024908906174283684406,17039685887048791119097532441885587752400951865,1043087759789188572639579506740400423495606232292340572811298132455889099489573509394812869209,37045314008291889781400,2357267558304572857436169509530,2436495720228595432264582240923,2238421686427551918456736684702,5397357526731373475494443725714463767805500075,380176407186797085380599830530711914345794020755839676,3451269787805790398988389506369520533004230429245973404549254436854466,6277823172430778835664778045441467269147210013276510788292,6277823172431001875801150783436906146789277458303827745478,3451269787805692415063151793645297875907325907980667641456255617637063,2297896001934901052658784934600,6277790242971566567294973012801763403663336340154408671959,295012731672674566862412508,28272950381409293870025254051525559440039820253435875070026972935564008175,263883642161099218228120454721857395441,2069121502376488532262019579972065099389687,32911838036754411625274,231612009524504935383246881190097382932806207516077363933232012550007673560023,11240572043815554733457825092640501511876254689,127330048802390277673990309530602896664846311731094578074504424365622439134063775129246712,2015940298360351499623312207767610384361210982378783397825986251006417725282524159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14609349950106720271967382959722105282923223711082176787081822087128860142255658513037342533049005185666395123325938261165150734258588631887048647981556876914914247045163498169500082563738798058326553888886336601275290685469957030560865171162196869801810636542425320982448252082675860893681614175245489453153672101690255156591055785604054522945671297389710913637597083937120590700869198303199152693309097273531730447159636020313783227515242397023825013026287088367336760568969347629479902611181280648337291706251343850393687113527609292984439758527726987983339022789154459008435786373537391104326776294249329997633784786867914843089850148987464409622694479859696222695191941898436660968858728110754699896446477903304074392827297120779950144941335828696147900420515118714194324803169015377869789104539969319315595011416564908710022088621062938062669527081424957720856724056982669368971822690948439224607449816119710591360402442409978718070460777591326337860703595496534063455774816113134828092096495517242609855727681895138039980821039754614062877513804804281813925936457027766047219811852035740120408378098319029272516670157466206787745957946326629545631345813809876247468262765708968710549145081519759672930075882711687579604933929537811010636498686792876978452268900948184449484290062732071499450470845260429515008427739562313596833859872606847646627657747282553488273498358384699039380931821894484307280176324358858444591241227459508992515983459677581768385444805561460437966694048397416282783733864724404418304146720296091737506572203317813423100419070860235430703234332339230614445674925630663651057652777016907493712166746381777566895945185300712933659981382909249289772690066899334181798770778118370837199774220340663807723641319233486776127922133556978277927682708309909410722571577865573127799187845007319771104009481833240198140232099164773250396718857793183424209797247313649066750799004995821374000669241286545290382780997144177701168371317927100573303646451632310698581930160896600690549145141287831906394830603514142525099100617260658312337240565015983961588079689006908159150327727927473243668777665404682646360619742015992512616859935698563845324536080236749152406390845252030481898017259800525671092690149832290127005154208916501522931427065037695075669225392575510185629582960083710244855337656029501008099304832046743213868447279781129194165238202466231902869245464643475083805245839928593525549813166580766729954562534824873906188936810387025044032623366365444473001122988412369336787270575733050813905927607846308761638994774101031108468691607521570622772221413505968156976493747134032587136830848509210384672593729245218759584727681249517199092286647088693516094260023452348598496269002939949682208701279325338423258987101432897553153185507557053310400461360761428272291923270754975150816480181276099062054131062120720571154558002843522056290888603161384)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [249915310095089526554562803173517171780,17850412252108077153081858403474501,295010370201160965587344523,421296576962268593370072905181912466429559194100361326031048973485,85080409585200949090504828480282991798,6277811196886362546246266284447947991924146952565253643564,3451287888355626693118317144961616142582985870779121930033973355847059,5709682307679990442941291343284903423822798239,1747775317402372344328459111946112991108518,5709682307680071592390374684877676746204814760,6228780282137381445522970502033270752124913022263361019338,2169124849521133493968584678859,1897367391607611380408567781666613299098346953018808398118985112993348559727664603,593522905270057345984512122461195089157601,2582562667288423736714713233385997999959616547434375743469973583379458229188471448043285930987332176472908921111262993909,51428074545133535138498180984105192071646768053394932581703159,421294166285423118912180668034048417322386777413034288440537423352,6277772272346318882026185750932074234866639682532783070715,231610242569608604280927087553834851986980255706711264373683453447367919312383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31873852600723129900452059743582774442361450353396866800167576826495879779412738937022492729356477838146404449034439827591279676349115853856720199893002592148092029528882109915992169992022046321331913099203108351888179247048772351410421265620022991404461813726392513198645394848258694953567569364375179925930645879353980494098217518980621949134536314553423825283404750919763383692497719635740838636211961589241421506281255025214030766461755891639800030928756015754788543118675129450884126000144037845152202181347752033728603871505971171460443559361068523584660569116678363065843356916817793641906269470818919066872258466866604681338066234691062577594788886520447069011322208014759069751753553934925261352087425766852031726556605772394579532458310151198251694882900774778682710040854200991007329340855883722797474223145889750764094319400015591247875806992058355936228694295165241180438539783615682334568297726484510358317689305868842751042610195463645305670223731211288446387519223175926667408222130628064635173047578787550679523398113187150548569013135930637101016165796522482880420867144387601351063726871130056262049703058186186934777909761737058072014691224092236194417432264494933427369557677219855441534809889301427481670124572625857641876705558743543187506991591464578601410070686686135927769257095162200088140554244154520786080881822598303759562671070520981387064033666675184141370682124087092568939106895158728035709826330424483313172076822266836468242047873840598814459470051397026112436755707227394755830615646632881186028285448406704442773252849371639886831670204065926812013232557526346739342504153892816719960024730491015280361332317096130465401759335030701670652282951040782429972726298758172165361926863691826221631157200982238062922199677759621862561041299835915130999635756700739058155652292537040964198810980826743773816537344734429975680160656749587786861899405225348508601821109151763603301621829526253739939994927942311731788776548894222294376950388856212473123374492317421289063881306335734972555492890965849795291689237913207023015865052464881857230083292120642108515966292140601673652494858511532036999523461427802967239876330466807627182366886626420499735002034614876300369993017500042441917458064484427889558418678499060287772457302835962554085003368918333617755308840817276203635238669816754144709775104038696268877690737635633746542650652400393593730691318699289328318040093555118721099107616902001779243365665989228347341230423267799474798568799749355987951074314207550367169073225061651914315670795243099681417371196927765251440928612577113717727884404917660585127149061426880168931638486477802252439916268845695926057437619758854143335990830332352212143439277837358959925724052442687235977554089679985196124988276201760106948964331638780448486083497216667562835057838596833100843071154806709137968064)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [36455018197933184130568,37192671561571062816265,1725645590887794898277172988718250458393822334516333473045919503162903,93547122577010802315852259618713501895382583909913,34831632655242214120987,46773717464512487866581382519306392751995056823836,5709682307679990442941285587846704831793700383,2436495720228595419067758452259,28272761651909597158186437634397405672962877733134451369136063610304765478,51428270710551634529826436836767861317464759470634865341668912,168831266131175541692867213699493436983,4129898543899848922490707779128,8544983069371680618447770042978919029970806968306387393526075649377380927171176318327787221327454,3451269787805790494777767255144614901943768024177500984282687519235684,277154422952952319775224271699652517478,1043080797142365654655342494432448709622942608401944148244131631077649707137049717613281058429,19310735832795505179639968688545408,127329198869917682453044738089898303429569968770607206988387753528535008594979311733120695,5068874812544272311802952550752561818320847834101291985857570927484611,1043080797142402737072252055735208745008905755832923745626188804317566996724820205579564687070,85080896432399606901702945120019980008,64484176423550017317670324115112670507087662455663950728699637,51428074545133535138498180984105192071646768053394926676123387,10705512034115008403044516337956453098408550141,5709682307679990442941285587846704831793733378,2357267558304716977023365717776,86969696039657153885121584999677923820174651301649,51428050016225415224515380385885614843905351581989682751643410,634615806128251206841987725763265886415280387403489043,5709682307679990442941285587846704831793766169,315253029392929032970737092692224550501874560412605566135080900330208554856256245160971370101949787372593002562625329,19148862793258991468654534812245813,3397344955947844975380983376491100293139436198182047400741693385809733,3451264850890187696029692429077483520238295120693638566044295588945748,16949807818608190974743135815056456709909684067,1753127426524871890800422723436,2139381646253007233267261906798,252572792570510914360918649774166941551,47811997908247223259213321121438996723144646232332534769721214,421296978868431117795627429425452606885537217103792960916155211656,28272761658492418145400492366560772360182269512074822441339236638239170445,10705653616839442038890063098594905224551767955,573443560339511926993335210686003588776756735895666456247038411158450744939303563849208451533945124626399,315251826902414994510602293654819775525896035602883036192238489947159122202285162716293858545797385615736499930046460,670544265495728435113853887586878044146072754178138111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1260297602267513621257327180829562907173519616336242246646404686261524584431762023263036271544996897777564686969503053233096495631813087531305762824994972144570439909547980278121531058728458760460062227927761489777579936143904616178621009731720876723791669968316444569929585254064501234638152875961228457756593170031000984900419025724395570422019390612544145308196434147451323375864023120520867750405798503752964294610706480741303572356120599007105577602468766846011865322201174291460142593492329011051325486210172273045000884619389920144279800273214034482589790438149969735763072920822630253690490675397617425431387668375212293040708522923230608216655969623171832221212009224517818712805803984611567294429753883997265749662441525114111985984493378943747638634344794646158408311447191176336275252758621102099006574132123810373311811060903547829540500996671521685365943007193165575506542462214361126555324844036815748002686757883308473492363802729133959321941045850757621671832222795016153090717606758227519448323293160209804847701128348190396435087736979023879307247463646780649211692795708678229392909138208563989706069222424267943382014254618986235306259126602446968660471851312198895756230879072235009855051731793802722875424587959358943154502873415810822625358662130080114800891218605304508170713319827463175098026394678144662432874579180835146149516497976810241364790490647574706594280815615556260278866882178522370397278602124817199026511094564612762886805220560403345240034885975248008705063852330097151255015743972793269760147702836381269790432433949600850777503430325563392106202657558632672178538201988653813665574901297095017197782560359411879970060830038047653627958195184503197344535549156956912730772946507746163734426501526537977292747931874310771612147409696930301564721579180664187176052335211793582403471086289086049628073584928359876565603212952048546416868021668568528994125211211724912208987459644245357468169648690337700025428696050415308176174752014030061502870826279075874885844771104482785523979762324190202831097861142223216743760339887654912087385322874118358892078128306676279146994647092742404457312012475537692645117699985844984984973819608609980942546666962203699102053518289662527110669930737709251941978126713571961591536732331764991004893257767097387214154419511304776232727455391094663856442702789899679859809354700044271081917556109007098827465218599178572142038757864189605756944141848175669870073849399139865744404243230990580220893957163724759444560394844118991184390614197222244641800924118446780833924549099234386074568523113094271162682972659972116920605183687489851735347844255389777965604413265878695862212779370971402909479604131001636583823259019388204434414122566004202670358877733264635228606714937436143739624204639432317157869613425367803842424321052735891541273570249078588988592960548265370920069524933361896988733583274454325035403731205680032631917278066756355240950402453368662409746150150947960659792832675448032)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535588952401153201413209137232,307092986488422860904210518,696982703574217583366856150860193460920414,414714960442852169846311447325573766252372582785894458097545453708,5709682307679990442883256410527326901273305251,394966895979003665023785464991942637172037734491962612788176560309,10304662541236600580203819610644665,2357267556533577324573147832506,25962752021863400093072131648692411,51428270737490032709109639425098180154091288088928609753276605,309522645611320887280115902,28272950381411705061738339657263029783794985701182904701328397577370214790,2347399097134422739435815674249,421300192769057540902223922237884389859603608289806769831821091210,51428246187627267471304006295453379437633651788286826424738188,24989077512599129068293971209986445,229795910856321622413514427719032340253415752523335054594651417414014986527135,302259054529800367040799136,20447154954256206821151155791471011,2347382171877313787907407487396,421297581519249560558672364366375141319532727774552708754287239599,3424225909357095098696864064321403805055092610922414841744611735019958,573439732450445865335688869004413098346727459896945819122352959003280506301042705818428670886590387102145,286550102496620673577689539,167501957451452941892802744828595970506,11240795236478598842335585570526610476197945806,167502200929499868541395211988348346831,28272950386348620787079861413640860033208817455398710022902011113569165777,38483182629834929079677791162972340214457007969432229767548416755320924138828907573204855742193939376976239698396,573444107619448439474133629127219456235014570665420752834525966697938379001716748812062761384720693404159]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15431092838252849931371942988065040640155829831219592358411643206485501069062438529412303687073984087216375543327577346061148902205284419793441904098450835849817138019052874940070535712953461540613287694093170162228032516573806716721945298695905991142727353847579282306217490901548064761591245701289046463573898618711675534869826677789656828378830742801607737631370573349167555356115765045368046349587334338197691219671785430544348238564351992564740873903109777400648937877032674854177448445673092238290608105692199093347397098514235895884358587486360088064953075605457221656024545484738863572984729154923000082635462354648684534116206152278110502352650578732147916914905733243863489874756290912195091852464633055983784782175391901417185458671706267558708100416118668503479644067435782868615794156382325178959601222352043434964243181028328242968168628966378615967314506410379750970296705650471237078398241874791398721932005924511862624865946814016974594657172532838623163548060400464704742776902201383200783502023142641130088252972593059638146792427909131925791330646343387560963804616875613156584341292968482053917314063000647494262521163141889317620715571583101377864471274465709836631781864755770261989169727318965428851396132721212301643842804199186764176531919097630567112094013276491859801908035074674652066136264798144159780869803698051757692610801113734600935703433766385469129911083213094278855924859605581590396391593362196014192487512104738765401197304635718845617966853498553701357060922417843626278922246124157317981055527053590108653308371185185643998758733732751032406950165023528737817912346087471988711608481505386406164130908116958217702518950164669777899003164370071030889759039041880175201151042171678783929909646982710753555728241082139508742458753849674886749141636445021486986957896231914943557993045229857440644163294088355434433097677796362063741072119567608720754699009026031159162100200746147654262061576822674818208426264473570862263691430922107605918533655958404253229730098211488337779668923625830976406091755612974418389702738799986833441814620457423233012389454316645058136909685558055090683883444244594638447538934021797792749908035608089659852562922529583735149878514659914433888546246596647769517716380003636554089223097439162019615916141718840891448122308284948746914221638892450897073761813269265945442790891118640853468842751616875702305037189769529903495980128975360337895122765448993406040903253098094187551759857781477103000643176266399789842529520026000571640473232093723289533273092221649839802839951562013944509129671743236919597631907942598209190332664288861322329607659275848815795983429159757440943870784243765590300057981388268755994807957999244294018806392424037389384436367855272455153511263188702640826859059493216991977866166127624938785327637810649294582523132585274379845964835950198202279584787316806367413801615633983050220648)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [295010370201167567220515560,691536856150918650112532729344156182192989,2476109802076023400422259467102,25962752060549764262578405214036835,421299791059036461562294573359572283030149642429092032474850272239,252563705030938630862013134181615444976,680641837260320210849177688211651086853107,4120019202840044132796371837940,41525085320866557725279871319568893615083721595048196669681912696675705855]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9653576532521449706064172261446738410043222929793688068200915251784535390303620252778655187028650784090905656787458010903500788974093697162727320529818420433928250853475805253739402515929418035286720394786105791190660759958528609458548877455623910859175401895680377026901574172570705160770405132903192130474106871504765456202008047402728591350287403426775952645668172065490247374888093721485627666130091930219862199866285445325239126413156269930244662345380885473777588163038663391388102631016943520689466596634068908979147611321644007361649751976297007879670219107974800582294073189686217170772929055704912267695138979427658976208090405999569912621241399795263228388004384859515511882303197230949822401056332457849620251740945225153105150520578255719134480823250333341432630571382878286645912927569927349664651327497823539995939071448528354278775195437440391024093377304288146619649833335579085935530301954924573252346851844592018415981398188482101546483817451311961090011245423911643927001914233078228633433794365784226638842678949996374831945097562041156574070231020518851281752300853499326979663750205851486868080099396861630228720991557162020570479823940654919636474770583295070930241478976805114998067947538922114036261678823792638808145541649444465704301713569528853276738422641852176350368901462004476262939732499462113817416854618886733348796622597705066775884936517952188101906642907045181059914923742173345974434884082532765597747257819021294117040302034536366760994132836621781614343516991465937938759708994266926625076989830037736880742327363237573314893156786962393164644662479711084770460183139516225680541162879340361352725298760244947570985053335149847445452094327027724626452497205319608166022897366188720375310474150970647033949726550877140231608013270802605282344170789651601943386611333249678908678525472207011559865222376294906524270272786121976868218328615187924509715403230186669317262754603230268307150037738509012803882153357146548403435286629895820558731784571647879972821120010710746985806716014228007951374085779799273077090684508383399809322840337761546890763389113122458291390243141029058568031955382111441455428941099981332847105385957374595222685612259554983493598326992879641386408082095189457315818337519231549587443095016090818062268852428498624979970078612657565540366672053789001337718545933216333366886219982416233500595924966479574567012917804980291046736565431148453696748961389366487455201756603834287769586706110586146438455587257222039902466480156963979541760518814911842531994583386770116876712492366614958725695717205846735561447948384043234017495646829380365383582923424141801174896532630845181296219318239975442988747706086083850603420275031866955389167479478139625525660656606140886670163058219773877217028411205915487782127803616107216904253990341258445311949654721725)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5397395620408969733193057233077596967095444492,168822178809387606603971444087015482382,1990819170132204683243821605903,10142403264407387126731452154553360,766329623847435487247076743552053241120867835031495699,85080734113695610434880810926968808470,85080734133492979066594167933251494940,2416720116099134423836301370397,285340734711810198651151390,85080734113695610434880810926969332769,259947093583189105867269155,2436561009897618968197820130341,461828554846816746537985063,30992789678531565876414268742542376,29856974740725743986936139279148073,304684728399065841694843948,421295773370616881379114077290972634508287065987826964849160004655,35421784130496021439537,301058541308287839143502899,691536856231969060364920366684918390989878,307098446706524521676907576,307090477604956506113713210,229723062631075845329593403,766340585778863064838429701966015890157887257419621436,2515686400138556622119386915903,421300192450238593602416430068153217346099754849720716059244667970,6277772272346318882026186643427425064517416341487608046662,2436487257009826217531498341448,102820193353,4143813095423583306,85080734143402544010713867017989530703,461828407020607583086945360,273244834714925284021347409,3763492480676610735434146161746,3050356800613450082206221509715,3050424501049698372593137067093,766329624471954363432203392286941914968613930919175254,4050661917871631396599383663704,3050424501049698372587767833689,18243686561005654557808087485114705637470839902,1065681701128784267321395332142932783121537472054207589,388084079850297963568538726,696981372966780223431342817348940668380266,3423140386208719980,309521759915285021760070766,3763488853161210035830299436144,10323273131373531958878941419881065943535282471914682131575,6277847119135507948604395339806452657086928093548822045817,222466703393909317098972283,766339856232290073325272138852058081017046297667347582,493260478438632557954409600,2416716488878863553430177358978,3763492480676610709049088320644,10304702164983951444838244588397701,3723877189608053051911195862151,51428221679674158033513250532305341533138238817616035016811657,696975391846130435672271264922239427552395,2227012519653604516969650643044061765903500,34535439789602838324365,309521760167585557207360654,30506011840789780536712617361974416,2386991415807583766335438627986,421298786796318585654935024835130977038424922834127789905312916629,374183153098463745821511475211967241250153042697921689,301058836456188616423285914,85080896432393560500852723380489987227,3763491271455481086042254517406,37634781048553328583839,3050435381382074904257051632800,36749337333015270106273,2466267935355065087440246285475,766340585778863060184346834960709602960861005742515364,28558900518836120726619945607931045,25962752060549764298615998326023335,421298987246639548845678127293572345579106386073872157299975824553,6277772272346318882026185750932071816719690418508495496363,308303093296051953671120044,44214974365898902536844484252674918008472383726766,2416735833167915194939288626351,2297829508800906652854201263280,308303093242002159461770417,297423351251352848142476466,64481527938966921497869624522338571712732813491945415402267844,309521760131583148199027911,17039446328262478808116511819330506884757202120,4120019202840080170391631832265,3050406367162404153156858979530,421299188653489171395685328645638756631798773398830781520703562956,671437375683057604647930438034640251926948766224063353494144984274,3050387024349290319090063025363,20771713134087214659384079620973783,3050387024349290319090063156441,37635789863667294774493,309521760131563356989203679,36306507388855183975649,6277847120962875704225841603744359125186692388819324806372,19554233678300153756698561294378213,297428369414349415783277799,166173459731331928607828339608989148394,2436557382677474330519436207339,1938474340153056681988588876679491552421101,28558890586300848794977315641631982,297423794045288006176941295,2476149696628070683185024574705,309521759627092029271745781,6277847120231232588947811358077149384661782428173469132025,51428246235520676349819390756369529825798780769919979501298939,2476164203737996141722784834812,20203657036208629018215132821890301,2476144861367676229619079423230,37487819466748268160256,37488107906052837647623,25680714304861597836553,766338759303235254647121031917727050508475845588722955,6277847112923233889346762641597569092109817953964220917007,2436525943521749829172438279440,51428123584990842846941648451210060870659573480642645843158292,2139382855178772791505962837270,35049241881443712377145271124763927,3451282953449309708338595712779444517325468469900250152266344126915867,36158356792969037358365,51427510532884179681607198608103355169806188695859922497611039,74445774203715786664649797383481402657,257528356446190115056559394,3723878398533872664338930378020,3050512758685062296699623056678,6277859091757099369325347965369304386369413915964312298792,51428246187627267471445565754096782418808544148350042751018284,247858867972308196580271409,696978712887878944851374525505055321367869,2436545286334863663240038786454,6277862078699910851364017376579811861277346278681259451829,307094167260240339969451446,51428246148709669694374030349023087060118730745834564046202363,8430340546816754728970579322291720206569580031]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3127836364245534792801426110314319156836221435597473424074686130307933565593550813617850326978693717694962944990064146578838879532216052883591485443126501295803379069853737717909912390880769098341805071214480866907314320724949044710196713634401484742118664826871549696699221889992649928071647538810953997179611103465645793003692011512321490834691737103929443762795540729039138634884269342514354210284642780339885905384905863771860594365264251159410505567280612851905149323665746345628943096751235413707667591015320595158101868271850321143861403823415612887768692724181247153081600226148089877299632056895859373527113770716715701685469990604405151632290886440651768252407319446013240586533857688739357133828138785865871249821575147628438391624308537834752058146179939377107861962701971398423334895092614236158274267982520025798110450348490552085850857165150227018014975675322337811553258289940613242459285392735020205112168761992292848357839359966313799420840420570605608771352141448835416979010817499817721002858478983727618340949282534325490015367391688582138965704770552699734084480978271514928013623582749499312060809737944291542639594851570530976313196108890841403332891347850071920365146587240328591628712360774629044709860093561714545301255384927875630533727422515062536138255323308161976637069327863615215361699754441216147025970686837444503892322466833769808060549635636013904548982202849219944655958606671477832992260850859507923069101845917969531966798470640246283736899717371594280936140368168694668865540756013676956039163828237112690124785094648758921179258182203773222300550978779103440163895200686875306259693018296942128564099938787264733682917736235538855863746228033010777677422162396365538610322728783509677601719798060128673307522610245303113475249140856106776531029449398736612042815577631735769761529625796798812033915443518592388267698329285062866310089151618950512625428011686060468212886109370078303926955512118942465694377478784071892559268824413024416192670734175475584309198511595018060443262004633513118538099807140623919918043021655365183266953143340338780899928909440526889657493830435227709390383643017147262199309691287104819505825137944901823648849684814952909097508146848913334339626910838350093526246721977785369156028043020260700112425147714579960581180161036784959443622095361293176166859706447812113934148287066911688344991875002319778121652141072909576722630490683004647259633500919453550386520117423437204338923386488931081616544910768624525577329585625497144269380262176078708878751561432647690206687538128820965303990730707635144223132931409875718680246883325067555943134719444628281789057865968577435284839238854155644747656769895693096870583857091088769259453696051596126603075944586454656763690670600497195682429011572972702267362192281048316385504736273700760465823069021668363738303604528382278962045507781850009647981945465412779898512964261633047583885496863036391741094707827776345933396167771229588588975111240823785838004240505999145855542123118412229681732724408111066894380186512813864260905034486082293815227073994551039762623247638041306462147671752081017974320647853208918420411796859539139401294461883094042855086559197193744251761891019911155905457985824666081840370990206922323756683139492274328354134943432540253627624540265705754859932397718163631946862473)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2069166696128345225447508863867476994958906,307104349142302925967631932,205376111180557190199366586613709809398,766340585778797711348146652414527814953195125461133054,2525695103493445145635467241215,33832128924828120125821589575051008,33832327020619486815331351280920323,30830530399283172329856187434968837,2535609513438380711118757668614,81849667454010906777416687803055242044370350974730,81853547887129930875219642709465898562784730425106,3451282953047452612598548248327095257621749288785728932710377531549459,1260165177169609706096111527340017896493736958324057877,223678285904993688700593942,275662981718212695444563735,27894846077250054006553,19797899940475415060339222150620958,16633566694164501952319993097529119,696981374021623979145520266242244528088871,36601078573765005846313,2268149173217337386396398397226,1822468997524277513190264514348,24339961177119318538453712347703086,3723878398533818590357076354864,3723878398533872664346716022578,205375867702510262222590531748359710519,273244834714931881091114808,20284826335851861729320266833143609,37634654943364911507287,754365772827021581379139706336058844237564024070121316,36602663981589582620519,924931777783629687219590047155542843048823326352025466,1350399953906351003008143738521060515817361,362693684952237913229600659,37487243005998113793941,27585225980556892053241351174399894,32174977212080062179223,3050406367162404153155515983768,83084944741267384262372136243547482014,37635663597914204383142,20690375447992825597617590411831210,37192671700111676975021,766335471192160187876171188964085533424544932917847982,421298585904588033649742085149074635307481298496528865477076101046,2436495720228595432264582244279,308312833285020256876308410,304682365846738904432781255,6277865080990987557309814801700951325869590145433230288870,11419370059211776893328531319095526480294619120,93547479476062215473532189827452435636985968109563,37193104116061560678399]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 35979814084630690732308156338553909122882496693040022223596699502455595716002073423151546823318216062236688676782958221726943298513892198936342401686918616867467232245147009676811636793520919565590068682455483390746605537159823034222979232306566027414796112072273977882192474486009810695904649723104530958465817496573014123679078272320530600783585721994467633021469962663078973050324341132679785331071391587394224721832173954425604701994551616718193217577237977998343413246400285912075588882436765798657969037196623371450732588497379476472410290652955813344401282058729451165193074987167225964371629184147401905951205200290985414515969578581255350703961929787911132544724871026316805807822885013033711711394946857999171254179544188522612912255268783894935117312515269689261717038444534441018813596771947625068735792021310378347548119493599192832044986237534220776039480834673071508796330941072023587021662059343031036481205544124553162572926537712310556266923028514225402829554591468053891738751183166647641091186269323037130843037453892124335364464526010327083260938770017218728917519988165680748600971951388520455104287387392352977703299780210730156137919092423409023229948113962338918796836002974332027676967949343986031469888018069193587067177188523814676821258565197555460120129250570650434245036358075224062438141800656793155866629001126675037521131105484829574438719030959339782394100256139513551176751307203165619851284285142605260114069047515499661826632478946936876062371681729007809125215332679177414285187735849117546440701821659577392827566534848872151186029003888491918364847153173657959141845722788974739479793650938484464281116541515991073639748309542002494345914391487981613323970265551912960202614223988891467265568264518705123193535623960217114008054828530108497864453193704022994151707772885614675764959984314214019279666807081967833093213631480130318049428219926430655675183921497755852290772808843182732239192567234704773541137801535004226737832258831553726385614924005229318078597971877574007124327420786450323775185214585777813187053219186918903629164509595516198668120176151531160460406731204311985928492053602308896384814883073521155071583171465951263327641033545255720092052092789363548418628618980198501301231939350957766540399635035016677960954372597595482525425300110659909443482399619297869639843391860420729923255656274778998694601430097057977361684464129112379442700147232805763172942581523349997489770582193607249346812472953251456211884625515688587177409749351466377978024874276467818920620716772459293830282325935812821146660405193384113933591721740245746349627125893551482568937344370350606137763758078041880110901548440593136857221009805712543952952299576589334485221700192592891738267628944102585789507654785632979650638399507187616595326379085145346934352287017417298010809050517864373958473341123943054408541792855470653347580645649298646950756528396397774102245908386215724804439665878933335427987720612752064119081761338390295697709206968)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93546096737281834881060866774549209979890729134082,11419370042593830767874836108947278789063649284,37488324008449295558664,37488324131611509565452,93546096568499786883982815776732274913647684659214,93547300982975049016828961736205490696392508090383,4594082886394816528,3927605124642088977,37635645810052944603156,35421856179289668888597,37783417958408547641366,6277865078067716700949483842832244874080269889729755260952,51428050040173946741640790867066002056563646921632023659849754,276876482798848542256015387,295004614078322860752021532,297430878387744801109092381,459410555597586292834478110,372357417537512892522473503,291385954105702490733389858,309522645611327484350408739,459410555597559907776636964,308312390563164690628421669,259946208121428378947201064,279289021235282238562314281,308311652477198167364380716,264782796915679820830976045,454574999820965605759789102,411053227052551430178744369,2337507670653596717376547760178,51427804804964427901620227683338924124702050061079259402119219,1238086335987229865071686887476,766338759793944212464737215218154254918996546175805493,2535609513437822187798076270646,3723869935610413561351290267703,4129922732009214690340228737080,2268167311384726566704895469625,1238086335986941628096317270077,10304553583165017636569135665096766,10304702164991478743359784409114687,33832327020622881016240913838647360,10385792185693475230774514389133377,20608176124192823071773857920723010,51427706710280381027723886388058182923374885984842158792157251,10385831800987052239343518724794436,20284846158609854566378692655392837,6277823167679471108752295874405708113874153763981692938312,25070296340730316931745904729925705,10142205168611741242949953351460938,84415876746671973370733302711711672395,83086161774936595842370646887915399244,84416120006802767036113277992681089102,83085512698250258351621328679371319375,236630168396478300087043061359214995536,2080039781052617337283866620197561972009041,421296978574084225107833699833645759451315637982707579215517329490,14317775398827192630992840816747663542198675539,3179183572322485750752964520020,691534197289090749127813928426111381809238,37045548195469024045144,2476109802076023411418449389657,211586961295173613380839514,6866412216730419910959883594036433905282833476157209454686,276871612173775768615233632,2773168248785530329362929559649,696981374102595161235098419262841076459623,696982703573979861394791368157268372236392,9317956058758073430759218042018397655946250032988809209967,76337109623497718657709129788471994581515032386769010393491569,3783299521305122785448399153266,3169350170737839209475057133683,372373504827760416759916661,1881890118967272017599482243190,504140810923327572298606711,307102579389785553017809023,37488324114002409990276,28272572866455914564038776331387094487405843350285655059470496315133569159,307103760846235939496831112,461847149182795861154801802,696982703574088819461061451322748981094539,421299188113960931733449603960418859478817425964336621079892502668,307104350925728376260307086,280504588657422124186740879,10304702164991035156725125017774224,309521759915322405422934161,25962752021863695295038106232694930,307102578525087812459997332,1350389322679107626046644106750268573067420,3451274722712230145069177436954633978923706037228516536649668823001251,31288920899224704034981,766332912895234391215050493161648538609821363601844390,2525695110135119790055116449959,308311653576219420471175337,3783299521305050719057461848235,2535609513438380704520614160559,3763492480381246611295070234800,3763488851832612105955277449393,28337441763843861031091,276871169560024181851695284,421299188408250972741156921963270713902146858404422077846027413685,17201464286141474253042658635294902,631635859755516942799583328910709858904247,37634727007558166063288,25962752096817538851017276697389241,4107678716832426171,36601799402618561013950,32322569069099636369599,23319278795876943833281,33059411971728812845252,37488252021223999973577,22433835080338885355723,51427510455061044281558516995273478774989605343515925642913998,3179184777706134175465432164559,3451282950235016685241200404517560201062691743394879068067990301223120,307103760629918017554524370,37487243104964090767577,270825949751560991858010331,23319422911065019689181,163512407106055497606972960848680134878,308312981777786339131893983,291385954105731089848117474,6277847120962875611647769909907812497956268238760423368933,5709682301697571530745411503067556399972755687,85080734143406172115689785660422924522,85080896432393562271902303833058978029,6277847116212103086287828333007095647940506946817205119214,297422760703314519340656880,17526131376891973987564163433015537,1822452069906255648387078727940,421299188653453252800427796877990578208640734488066651628135426387,51428123561043771716601443821588394858495452383561062804793837,225993748123297664182642430146966759923,766338759615467472144172674885468126819463832112900596,3793203037191682791815397779957,1355845140529606680952472286009100484782584,6032596945301983099970497304685826083667671610708286482943]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1284731771775703948923690397828700980070424675324660583803842798437465619111285621196468627573352957859535174875045230788136837200554585575092900503382026830601966951880851448298560760792528186728435729206966207830671235679918099284610023364821671931736901424174463515199526328072415841366923767867707704246896817258084287087151121470319222197831638842093398267580894987340302766947631336547195268098891185125795440907933808293366793811938424555167890732634976146917862749129569899328923608483390445101264982447710350202872593582401320693127464531935229370803890793807030068969552127972849600455006985144068538584393836847798716490268386587026384542148016434070687549761644988811455823809010311049030663706175072123168104966723748810105737974334872433854133740448184353669887763703776583889615879568391412796066958933240869140992447450126641757064969813969743046737008225822757890227913325196999703776326346461868497686896576919449948857321740060727337242352839213151651863467512055087644113732304213520929566833878842126973906694871812177352714717196667500191471212455970861708203920362366412231711724666172154831736354658633518263056187587292488287982352066458308571086547543544703946764296747014374386733374259385433443574438198724834163180414993858338332152502830115522193333804389178825442089972651224421167956665101189591460893121083400193308733708499000699870731468987831009847791946132010599438980666958364116813062834733512691753403810149755409139895344755631118922666235515103606974315928793950078415667010183819844495373962359971150334918629297113085531386474377460882973897561405109818931673887896977271823602315305758200399639466190749234600720865290146066353881323995404941051434703855013002510968267674592673260407639412935803753712396160077254271987468313420424557480532538000454761465392527216099096294400362106738275079502625240521957325957304308374534646367346608703622673665188430545970246939232764867006066366871234061191382569526967911438297440789751025094657890527138212464849551790169144257603422317935043115529486153739052809618843485312254187744113259333122452780681829536026926811136154160441110340706879759008312478080528040869302589046368849712630842067432540163053869402656720320075572269617169509217167892236107247845208334431750340753179462688761420067323086291798543081178450399336657987911195270870835500241600917197853908094047397144189443837963920368537435383839158805243789917612373643620653488796659007032809884475437729288567874931952808409690096090776486394579472704791836190607822836648550119204577605075649049328407916193497202684322420901564960357477998669570730096478379082204632274670651088118911720074999599869069813738038518470681795983075061658189859774749953317039890168783519666885345012593343095117981641488541845316049428473119983252695805398611456506247427473176095566007249823171544622080403132976447261877284767531268237667800248153517439969513920088209235612533202482564381253267547739157089125455648608649339649334520558814715702597431296200562882092629957486998487617615676209067966770082140803117263918952153652325456532590804127717713587687389671326868984445641175323680657049512405325362737108186296907829480860072379673314464515404086167016752841920070053394902909938330559710497741366848955928392550740374389823081213706584575540645763565486303146220361625322857498310727865824102354300382479221544758)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2535609513438434796092506745348,766340952269407660804420752160760659896190203296393741,93547211801785618657234306413717413049176010697290,74445774203719413442108641271005522507,2981114375553048459934852590156,4238861446611476676781947234897,3496097423040212474247213230674,85080734143383198392956350007671040595,3842681952546502449131768654420,766340585778863064836644820207915158124185715649981013,309521760167611957567564375,3763488853161210035821708487256,10324027474848199497684398499397345489719334343210611550853,279812878904908069673603906664735582963,2386991415807799945715159051032,421300393562723355395002519337806834421504275561699947566658399175,1257898210547538440969978751947,11419201241271946641111182090539718223962942413,6277847112922297138265707642309697862434185678976167816153,766331451393460945371359621520728340813175967189412841,28272074094277129551657827292626860934572953617148119737983970431394491382,6277772272346318882026185750882510680535509879383688326143]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18189177384243846831915274071264065147265223677460418936227840217369155161806863898051998343665749200468980514676074844831405193142952804933458825689004063676658612175322869757613756518324348489898695019243816342729807296057635417083969790636993137652360604852100170407325303792616705806696826120916054074519923566789020174349917974200211577792219815991921228939012063726395843943617791531266552308980291630620662214954891967580675335416756175480460030647860012411402033168343574017807157590763349722655952411804617186713959666841637189761765484162639144179925347478488393254759406647706248890815612227265010854048600862197738808135788180134930496494156377439093495449621693232121116371951227290311475336996931011099652202182228611316183638178843792651883586732429022960429032935228544766829974447374869901054831242079185020958053273509907368680627990304587128720838286247761320876232018000895727720315151721272094947856472851307590863443769815790625082645709037413972757409214530539390642083947227623820729698214246277725365321468233685769903838463756230634781665380689007479407214300609061579514259656198658970435336530007964056739269428785070721419989829733736568969981043884517747669160250640529888301163352010746317951274832705778299762647435241863417135578568897088753459744139733400084251390716685058646976502529423934730049602296799425984986780803370663126062866438290092121202858435898637322410226827923466665201920803230377020088135092284004842223796486879014896224543192074225373726354906459972022537194085241615758835225504269091131383674138425814522713278302918158277236788858069958697366884997843938020065812608411558381200613877894700772139224676704054268009892960548534494284366068710311909682178066720081782803758637718773480898625723149662010125335662550306354320364947921665132237896390847027213334697335027143982041925552904181609926788357633550496043228292538703770703727904880630699167622268935662342494143939340080778117933806573480007799272966913016937069764078468121250609720772973745676637886038549543824295601820639623998913270513620872924716093579106239264241187211047338307606824830797344990652270484231664746005850267352131838724342293881057151996708793600183369962144651726101791451770372526880453556674366933945148709910237910569245514169035594253889389215962775004518562955942267469713405936073146800853126421542270929614089131382807810252768756320162619296238263299450998778233619724585782556101938882472031142058970369822426612301422127188389205409574929592775386298047046865685612794099601642647213247363570097577933611714280011553773976927610892707430088918693527381293797461545402962505068959344490955010759591809452099468804088332170759222693291109156796556161210604362533720936920027741337616000128409515254698716069508622912029840421495302231937649348635850255590229863020703783460723552764564333904265871989)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93547479525062876310147328566178379107160590560274,1393945464022454423963767345036583743368255,28558900526089675518206931089730629,461828554846766162560101447,494463352555136346871114824,301050571432061099081247817,3723878398533872686337485450315,1812555803146926324958976584780,3783299521305122741461758979150,295010370147117773816507474,22828256823899741649952885956205579295927034191341806134709011923676730135518566820947,3451241809004688408810298086155722463245634616427319050915711971109974,3451241804987269732389088002004670447480622445163486220216069884357719,9637098290587798291611439693848937410608010228706161339480,9539018575972381404676505484111317622856410924886410800217,9833257719818632065481308113324176986111208836345662418010,9931337434434048952416242323061796773862808140165412957275,10004897220395611617617442980365011623679527664277205199964,9710658076549360956812640351152152260424729752817953582173,9539018575972381404676505484111317631859430971133390138462,9637098290587798291611439693848937419611030274953140677727,10029417149049465839351176532799416561614407443985163496544,9735178005203215178546373903586557198359609532525911878753,15543011306906145990316450031469648604198212944339061670569843312692818567384464043106,231608916922005206202215701810564004000115760413609571472454908377896096836707,290413121363323477049321842251012566315167779263331405230612444224732216372324,1897340247425066649208551029232142512530880484050342877644278199025015972381797478,3120133661327169574698898835775897553514760591455411950094867516913438740785081449,45169180346478356271361495837591599578675680775018177591014552189024808042,3451241804987269732389088002004673106261132573489362033071863164447851,15543011306906145990316450031469705477803678792425125915840317857654249080985212824689,3451241804987269732389088002004673107234807088802542503232967733881970,187009079901386683596414041753236105592235725820193087977343250479685988464364594961525878,28558900526089675608294316799995000,28272572866455713647731408912422396435324351087826273308419704929764191354,56377825827973983317115,421296175105062095612695928852599426610735132620347527090051492988,308303093241988962637884541,28558900526089675608296524681817221,28272572866455713647731408912422363762235519557159721080738194804497919112,297423351251339651318590606,421300192450259545689889205892388585371861575483090512304273796244,85080896283817785163665322033730825365,2466273990020326920764349262998,19960198792695831695346800077253783,231608916922005206202215701810563156424796234307903095981414090134005334879384,301049538324314384410586265,31732093114755835899034,2386991416988733892787251752092,2379064290208345923988044531720294942941513359145605211979755419847612695299959977,2535592586410618531096072563882,309522645683327902709427377,79750578218624738742651895018181076578634951449128748106067123,162184315222353895374032518914072784053,27156904261108635741370,37192960000856573127868,31436620943808122170558,3451241804987269732389088002004658481101909397832092332333166143614145,81960118029480850371522092895150175244157151769448803005279426,212792345033652725940268228,37635645818847963884745,25962752060549764262578406019607756,33059303885337755954383,1881890116605854540605524749520,3763492480381408787072150285521,696981374021653717518250292483452143021268,3451241804987294258305514688857353093064090835810845646604880995331289,304685907621590061551496411,304675872592813963555417309,10304702155319186526508251350576355,30830530399284500387288126004833508,10304702135968403554446448228347111,6277847117308452495964556695704353133625436215898757573866,696981371100481597020858298937996871642347,28558900523671824005078462306888940,696981372966463282975253967034955984940269,30992789678531565876379096182631662,252571494337902819915676777259990658292,4107678717906169078,309521760167611957566516471,766337662775419601708761997087205550938241381906689273,31436548886215157984514,252573441568105699873661650736127028484,3783299521305122723869572934918,168829156730813002631898220388966608162,696982703574217560394166525173456816287015,15543011306906145990316450031469705479996645019287099398225766539848117825036729134384,3763492480381156550302202998068,20122368936631224314107737525562677,20122586818915908034979266218962230,302259054529800367040474426,2436495720818981314615835307328,127328348626175147952672358657799900896821654624348567306432769099498908983237550965468481,1897340247425066649208551029232142879021490434174963037700961689558801527209930061,2456294297195670428757219093839,12549966909867292360882780815708243370078986780007895777797371011650410230974117607424247506087256,2525653999425120277486674521433,37783526016212301491548,93547211779986279364102409268881830068186043034973,51428123614923492773489721298582834253984316833007260419927391,6277772275269455972050878104424161059874624134666299813216,2109697680940103650995024866658,15543011306906145990316450031469714464213165008166847007619607548497380005605917535587,2282725271962898849395633472193066603786042252294432803931107322617469859119967588,35126762546024131374437,31731696813386354175334,309522645737428272843042151,6277808203731009265334500449626333511316042110755558305128,309522645052762382226632041,287751354254497071139171690,93547479525074177344289642597749085946046095732076,221258367852090647583960429,454574852247034997724982638,259946060457416992473525615,766339855741673670981987046301654823454739074681056624,425564321925098646422990193,1257880076069948437562737536370,1257898213499882300444222696819,6277796229282273074673325975094846673810407786703614291316,421298183924832781380514823847001218130335209622621647539971468661,3169280050826692272139925958006,421295371636102823476191938111273068001759881556198000387046157687,10304672454427731124352693495115128,10142205125085246017967721440161145,10385851615280202633383372511423866,10304702149267915897954249730960763,5513815960263471224531432597362255807943660135551996886082652729453948,10304702158946406058651975116926333,10142413171556249846133802480872830,26043881727983312981501561618967935,85080896432375420562882314982115388801,71786750255154611560057517348058443138,165508440006055502898292060618570378627,83086648671663730686843616574586760580,34125685180337534634809822071099618524648891807824725043387936541493112199,2786699488394077085223763798663151882281762728385209810847406673117995402201869704,6277847117308541726189208063213282129752971370775077891466,11240925980016910752343233023418602130311523742,6277847112923233785899593869636491284699415246935919340960,421296175105139923132734710338978589517377856748246361248242249122,10304702135972683325216325318258084,148883677782597999560405806020672302503,278652987300158550951615414086067700635695130936814008811462530623609281654185,290413121363323477049321842251012566277037546274448276151398527332755704065453,2816342263238830031252197970825375986692194402598495101581652776418969688729595312,309522645611285702908030385,81853548186593037870064481060550849173017295072690,3763488853160777663870545046963,221259253493999756571618740,2268149173217337386396398955957,307095495623888467509521848,217632328136715380398173626,307095494650952598994857406,307103759981399656179084736,3451291179967588421155257522767036117778702621175463569600000097168833,290170533644843099149217219,110348280337824833009084591246181799307020939505094,5709671415985387303434368606771769558005460426,36602375751213432483275,28272572866455713647731408912422320208752064472762375153279035425335487948,19554233678300153738653375117045197,37192960000873484824015,421300393955060173154521826804052720877706793886344132002491837904,307103760846235939498667474,3723878398533872721526152506836,276868955662447781113245142,766334374396877174611450815298514124306452811005472215,308310325320560923475488216,232140323812314550784962009,10142205174656370341023099225157083,1219712916790592715958150311037638016413150,2178967920445292723934438010335,259947093583189105867468256,166173459780896683451999504693614685665,2297839181240535336194228268514,51427657670423073319280418920872045802810051298544939408207331,309521760131525973862297061,30911660040108546434440618560204262,4209285085732682627055917477351,167502768866715606147261295601824968168,33797804220431612358121,51427510455061044281558520982957466128527560365559527316565482,37488107835667181907437,273244834823031467629719022,1852179558909848570153367350769,20284846164660239679188154043837938,1852180768130816098759598714357,1852179557138853052686190554614,81756933848534357692519516704634187258,268409131580566560356216316,3451291176552354558790629930484213583881782476652049289224967004007935]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 389174128491670310892807593705119878971665251925788844537990841650033429601116375877367569815427911772370794182275206706278881126697856912527522188141990506644415797019915359534862995844739411757345273991904596364673431003259847426769626621481400300959566567379871381631818455597552403384012776309830560047861025063593504301535262599958500418878157565022650340552912140020420352494507766694867694906220461849930216658438457911830396587293784832656635402737057526354558420722854826497167803554903960805791961201742380792214167264170420606036681585601671178017077551197324017086551429382801051306853205462757647489680007725422082008869970597775089547556622976842606733882413407003612816216233659367937936375895737555518631024703591560418350612844587558798730016846659748670471971445394676281525591200238623478847801533898159655217001218221471649723732796366886677541007904455984876685709330752286129534407420965795111624454146001455569316511425176066361694741783769508404631658500378189787897384796533236265406451695431443324596203478190260928473246404196360466363991686224667210355460473501659957515747099232253283596372958652319119813680771785184747531224122113615846201164172403872719832280850501116839530841126697970561550905189922444372763179004230709087265363057699157890675063598428003028842842439199271746462868710661117290463263553643162130957166182651037003668149462685216358888668299018145824140180995556635847829803934089281076010357717771694367961793118755581862552764797253636369839019459832160013066371506167755031718581932907625454929321200788008381483752597587279431076702072286967073061817334412351114739318017764131540569290789073106777251704140346911573080439833398411156843634692954639251450114921762149224131048622548628445894808681629932765162397661500796023134035679365034584376723701691607335405152710150965917157646468760811997939532575505429737546168110171751513392441507569126950456152033435881764090473997509177418170881845900228438562903178551261250300370277721539799312618725188481732617195666694944731663123232667343756692300229860776305677654410626565883999939071086205080690376743345269226289505979337864984123413198672191700758692950933793937619329170840746947922220244711943859458141275150471600409603958792371438492766062389196396889213074681430241323230383526764132123861024125752711448720841740899650818340963119221318626361945237315678780063111126825868655976060951006431030436786499997115994973675371476582967562256356801470087455472768062835879019915632999623991579755773144314244548064324135977448597622826743932307754629363368978698510468077466155838354768198498218429186086880354421770291099901543959544428639893248239962171586794650405023157529291744240567875638977738535737553526091067826374484241715051657450800928858850541483962587095282116454150437987293796558668603285764070710059936021796502565139813692995102829810101961177037073203669596647084105021384427448112617195462267413783055080012763280772605259884013291433465911857653038306049502211293432814624061270702898650544999630175080532016091159397400106989875434393685060018987382403635279801623290223595701357483581885138687808843739806080616432017757493501680473718788779063198770153572706510288553505577443883865303046977585465932568367622228021663835527991497745514308447931985159851461250474307270752149992627810308332698829554216040184284451581411815615751580134247006432960565886686088362521429044398594605442330666793012197164102750722770894872557604664069065814275191279889084846710340725833593470949371136542435662281038152504473691085107776119168099714063527724826689713980260706116349822442506540647118749853310105540254139507843060149774654738565587859143969464105859223323512319797)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277847117308229314286005521659859272182499033257593712143,421300393317428275462169231956914856805271761071606250598538063382,766329623445978512213241956106464973129226578935852567,299849024472060377393966617,2535609513438434789498658205210,696981373615975810048128034555024592481825,270827721035500162018749999,1238062155109366094078000541366,2386991415660262021921964732088,36602664190497867607742,51428123614927877010738312489125252988371814913107021362802367,307095495623939045312999107,1881894954818214500703236730565,2416739461273719729719708135110,2268149173217211279009762258649,421298183900318842691165755308614148129361483081279666191508877023,11419201241271946641111182090575969125553057523,421300192450238593602371817686061309601108703985926807684923174647,309522350517465499452092152,6277772272346318882026185750932071815391488811982987472633,37634672962157171814139,270830672514492581113638654,2981114375552940355938724458239,309522645340992756230631169,20447154954256502023191889649479427,37783526007417282211589,20447115340175244891023092877504262,308303683483742931675688713,252573441607618231214372233678394142474,3819448341754457868,10385831803403281015463050269536017,5709671416650001182430174320750046927195123475,1897340247425066649208551029238139785659480843000727324510554145613674433293496085,307100218206544118195171095,37192959791947214532377,304677643984518454491655963,305886569966530976859303708,2535609513290716609567498678045,296214868225642584234438431,2386991415808124235677608488736,18422615200298553850285640030299149463544999713,51428270719526714791058064241589031387894672887848457368678181,84416119897888222538150001747999338280,3179184781838330948760569818921,303467980349412797192122154,280497946928776286155484971,297423793991242609478184748,425574947808184233476796205,309522645683385077314596655,85080734143383199721626390246577942326,186110094350560027158496717833534418748,1017791214227927064858658581561290757905919002899263297,425574948528828354851745602,232137076788919857973079876,1747775317240073450998956097206428638162761,3451292826878363626700710641415176162579194509710348181156364039925662,6277823172431001875801150783436906146789313513514090278815,51428270719528542738660278122090862911705321422420990930366442,1897368296233281580412257536574683472032113697867885510427444150512806893995864063]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 93794995270634287703876995877495413583501168549290663535479153276332560625653409922168931019549698634361272900080147786648462042387978431573038294710664768597390782074252164615625419531528284648322177210503023970730303291294027001347821250375920156792081671822867911107996187952756482083382782069028111396101623591589853267505199400778599134767194483095509790323748616600213619909588376704814508371523754422844573163850264054122561743291602942291348186434900269552752880093017872818574431341556082999906861165507689989287566229229377027681329706145646064187626979166478617979364790971348504771326416597755134850310741619746038238043833388789440764143280808769945162552505194461957017134713368349938216791176182916003029685579998667741342201101727502890400844820217210025177052021533160809305331250249562623450938757529352303412989208638228021320154365645337786468373159311016610337706502752466525799638372901998820094789512704430612314693008992503446724025304211335046976564143249481962604170277365565694924034833581491251136544813416486483111457960316041516686587139671157775762993280770647711545083779432637669042274511060544181160997503302948141818332408363732177811589724113164681671299122444881663610022725564729238502584322039637917708164195802071172597755467508821601560494289842995586175950137729769698806234569045739808742105663603819521405118254176800580719027124730034481651685624757448513926849377930203108466084489377140639848008387951758126886983944836313405521674638700553370493860505221007006817022436465612025017753270389889199813909273284975854362770067174828525827483268134776260712645033559625109776780610146125268658531126158323270114862498646694875884343852986074964718219203056604253283696881522298302773535747125022387268485824743996193958257084523276627269953683100581290709717866548857796985555117469545594591288090786603318082052682651164314405435849696142764185182928489607639796583337694261021382434694483861176184654397076059936703189913210474193550099692655509813859442711166043780985400128129389461608287656915721396846321348434783135283269340322096482018088609265790471036432549236137729898373019903721475604290166760410662008315957698879066003937137115584187957760374365090468828017287223161115386240075904746358706924670026449458938259696458363929852132566271703314634641768442971035204257464705991622416209767990207433755897549910555586765081393659849215971383894680242186142401300112279984821638760620130785565058694960560807911083451144866212856704096021584363461122361824360690785857882199923672903393927388440863582805565160176844050471383105411343238513565382633362831614181736530888218457008036067833892824614493621376998938344966498054939843905454857566820901960624545610177025660716048397551875776726261709248146746013024210520747939661364065379066779437656703467152700527865401710628550819866733838344955886636053525154739172764569939923605072575945146101515700937582973494437370700070309474598970110168431400053381603360741869438246211168744322192926511914509591093152889062100860263689008603416360899258380731774455081024099821586049)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766340951912530403413481961711204051783013360662392844,256320610803686895212605457,10973240797101630572086985925557503430237106252,34535710009978527068262,299844891680778949317242983,93547479481510059010434809779199713352418082599017,309522645521136743473459307,33832327020621847998572786104053871,2270515502262327715239166976312189195300976,270825063190952745406738545,696962762638974773158428107024908833271934,1747775317240073450998956097252609201287301,46773628212524385550025231023449312197206785273991,696981373615856914604979621026630468972681,309521759861241826231234700,19797890041791246993900453969014925,6277838139669359011785307267528275961805560476681622696078,2466271569954772120498770587791,1822468994867730253194719408272,279289906697023172663292050,295009337021345648611602579,211586961295182409473634452,3723878399419406447471489757333,17039076246625870066642097822871702,37783526022810445787288,166173459780907564964967657078699667613,2495990595001978371718526415007,83086648750900355681845256570205647009,93547211779986279282952958977647939729530253914276,691536856232048340511687632346929394364581,46408252830416905764208795625849718115499338051767,15173054939335924641079401059758267,903974209010588070967430214778590519933714138139242685,15543011306906145990316450031469714464944049631288200932182075176671876433951427080398,2139382853407813291839349600463,16772011610451488073078474793501454906436497617,494463352555142944209481938,226096285172231957805478099,3090490886482416628670464663613673449104345248799624785235126608963935076222185687,1897340247425066649208551029232142879021468642144639159325123670817602106212692198,15543011306906145990316450031469705483285157485971426621180203573216897838337367421177,189005658092542823760695207181748124817468168255584187248895295155311772475084087721406720,28272572866455713647731408912511762762291259481147870098390439783824797963,51428270743478170069596339724823911250011341943750280552558863,10304702164988673973479291074097424,188998372847025830165035570745823388952637550066456206836569466228301969817300678629011734,33832327020622881016240913838125335,167502525477800362327216089487285268761,205376111140952779758549567686084014368,34015257279935338736447172445824655419748839125643514964585691148446216482,85080734143383199721572292067951685923,28272572866455713647731408912422385536983039883643156947587374318771974437,2416735833167969238120587768103,421300393906002345222190118932692922137523143451355322548508602664,51428123608937547174608492765977446775163212766887540235350314,2525623776427347999349089087788,22717259503955421771781237519954230,766329623089150254153587127799325172777254937484833080,30830530401702795198710924717502778,51428270668631381282003080072865672248675141099237995635257659,25962682755250377431154673724076425,231608916922005206202215701810564316286803031433814178508826464105173416358303,85080896155033330728815108903802220987,766329623089150254153587127793275229557568352364507595,163510216536476732373942796411681878477,766340951154103596240327945457632115281285244149543415,51427510455061044281558513671392143373470270322127256057786879]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 128925938039265753547149251323654973818716433718200386666088522840428592861917646050362546757099541979907968695587272044196439569093210439140656138611487388668375827594998985575171936832301724054126174611666340260320985154154795303668394149831321380635258700894838713332272818432671778475282270052124857570954304216231080313730136920674958756639012488642184955733618926105271535032563248213392645319519912385493018892111012142967262980313446542276459772781682330571659692041202541201873031512496145186727179164674079481996333014864962592644699763107758390365604564584828492675041680511390750966559451981590352304674938666466666048530739962924420826125068622423387875451993343998233423156753109619555962786273025411865222780552251740954202467257895640888496567517068698743009796153962675178309755274185182345697929870803113002103628285243930317784160201301320609751474044768024263277469804991649996316044772335889672110421691914204360538691564126826618290847163316932359348536732305358198699652918431050763164529881761557952254959425481632161534388150157636134782035113226949956134999765069093513621318737293906590405822567221099841457180057658293759886495234408346180883391749196738558698601463331079649651188995477237324312936713801590977015951811510542739169813673684756076087121984487968546554148199088661778458545464935180091772617850962914511962396869305266462330215676105956805184861793527278657137651694510763005762118550608258647619562743717765081591861058224439695779929415569324548318023318824305975768208478344197152420338253444290367341521464617584644884100001340722101582272796024387252092226589650113602745275944735998574382703470476898614581126237369835272246592970304684553657376892437525001399962024102807478770101861830368482448439331525298769699874148065114383540343418950247695020688381199416443810649751279867978085868134999619713430733683713579604427922725885853699456774194382540310446555331437167590971160341824572040686858296245186657189793810318819737260108298035189342341262847933443300573474546850806645276573454550236983214081000388844657529681161405638603944099916584407032197016055679836978812492874926755797616235114221517142777156300215209647852092753067857777485363902059697521334473017927935296572043073823057986617960814205961350473654242983856049705025017439718810076767397377873540859511638841737107385336789063632731792220818636326114283163990584592306265355883493550582847170635765703601519304872832074033803210287767363748984883362630827794384121770670536798060080160633668704659849646833922189373815533553118861113920277851313776878693035267092899325885400316010955845099246257266694939820645467676571047811715734441568759893576058008854094978750516925523945856210356355818716199432531858260384950169031656384672798016082235480949314612090489963975201846041539131535211093957698436453452094906380588096053395130578029101271414059673393376571871991958453657592590680883381911773290297411667389096315674730925199044574655239720970376890750626181433752853975184314018856781065835912040603180129312721212902940954286998473468055252895972)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [212686865038518680231740483573186867856,25962722369331634563323470496052005,1393945464022454423963767345036583743238950,3486193911581033170746695660328,24989077562166415892116873770611502,20608195903425058517593001971987256,20608195903425058517593006536110912,93546096568499786883982803685702542701383367537564,304684285785520988619191205,304684728561435147316409254,34535439787401395221415,275661653156333624854229928,290170534095339424681735081,421294165647860074754527343994710747983474419575620876491219415978,10004897220395611617617442980365011623089159796323387880363,9539018575972381404676505484111317631269063103179572818860,9931337434434048952416242323061796782275460318458574975917,1164430978512253589438049985853432327008839224229245871,1200348842751297859555823744302267698499903422405424048,1212321464164312616261748330451879488996924821797483441,1224294085577327372967672916601491279493946221189542834,1188376221338283102849899158152655908002882023013364659,231608916922005206202215701810564271549179746588176620806186303591920895079348,380875691079976754723986674289049994325532298761646966564314882435722502550453,5513815960263471224531432597362255807943808688356711131715643577775030,421294165647860074754527343994711072541642159849775638802717619127,673073237336849514713309643232697242180622575140624619883136332728,421294165647860074754527343994711072660498912207341614164180644793,421294165647860074754527343994712614163246497620860466107238757306,9735178005203215178546373903586557199540399346817474147259,34978161645170424460220,2495990595001978371716375032765,20447115340175244891023090726122430,3451241804987269732389088002004677759857429745210250873203007254082495,421294165647860074754527343994709287243885424540050333536763392960,10973240797101630572086985925539460442811184065,167502525477800362327216087286110663618,6277865078067225883084693056293695777163746202462046303171,766340952180112101938604423046779416483970921182540741,93547167178495882221706675904440290652997085836230,1080622628621150292496577882806149793529689428484830153,1871991431698296748316405052372,6277820174524117855063119311990861244760472901771932447733,2515648913992262608798473729016,20609146696987883517272537995064319]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 264250547483702331594966600629621100856274344990336058796933277784580605763148987282375734875591202381342586314047445995147844832018612690422452722810974224347674689043038768419718246910992236686879563774063291116431880898051688248704049108928148037750107946591372455022779450679915088683946658572635615009049055985382176449447476117705893443502652123266237070559112719120651867362260421141317210365861542346158130125250974654553041819375715047308473043192144678833657344252515846553376557120310314139251247884126768403181104963604465688442396834317189648448869333975986359828126614350936016429876959273154288859076477289006074961340211897289802354399431952935533543042929826275659377699242795700205235032290456699799218967935974445903672451951177885305099937832378440066400856693485181706654630666693498466822611795989378238653431732730013190380674851826861424248842994924959641437366021885161185202086613084425808017195511901649209537229359328734352468757643125505647937018317620533263112054546148547613269175227200174376552709380831490357088151758178493599518907423772389250949760411828402271284520849236033116001494011772068038371145908430652248363941964093068727325272410570613539481230008122748118623894373418511910763682685732609183848213466693603261933709854667344431502885485149926952814787160555310234728682702344531638126484408068636881324018940813499025224311963150868555259639966439048443592080753408074785973908650928034336788180253913933025277687635354514195991055107970316849611240136109291045375136571239277971966398101223227475256219712620276798812801073477665946770070490031362677117194783497338219655718358234543225039263274280366843124668837836900494201290497767812533374599111181779142066455079722714443958139542156719452249426663213895501920055462583153767394678122830158495550149432797420850146506645595495149555470775195736162603322860017980531683305900511309019637300412001829664846852351305930022057815426621055030302792560176608724006140879834432020250653879238853977329501662993381279880084212004224580860267419576379365445407012530159598615708101400719406876888379822086567549030460615436130527388836722197905688842255110656569187716184308240032379318374308977569445181388824271484696796347595729378399451112256467898364516728400168088819976800999310121488238577690341820621250085869284722946998412332588893481120230339278125166118398346771677332926598683978415351307241385870125639805094607415506108072086530248153744616829839181373210087808367849707840232376537409229355658547855181495690337698625236299319091888707804396040891339903591339841877855519204560044042041723243244742074447292325314409679458168078195068808012923851761453722932029862846528702120160707159526349780564498463610093305366795038530009846835147728413961477354023846851083391339080512318857941484507262935313691476903820042585229355111514365785271091602448390582337443229684689770355709836349872653776702744432378408521573617144614743582549875673809945483434042027723822111509799563235550730616367011030074077928495151703920109)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419201241271946641111182090539768801498772646,36602159508052907963560,2786699488394077085223763798663151882281762728385047670391059976102236534684300465,6277862078699063406711590129310687096866905342380080542904,51427657670422707943871086195223763183808579291521476193596601,2466273990020272877568820819130,421294165647860074754527343994711559468054469966295733686091658429,421294165647860074754527343994710747983467162036116396802360620222,3451241804987269732389088002004673106261112728971295081080224756151487,3451241804987269732389088002004673106261112744688068822032526560801984,10004897220395611617617442980365011623089159783122000426177,9539018575972381404676505484111317631269063089978185364674,9833257719818632065481308113324176994523861001437436982468,10004897220395611617617442980365011623679527659870837028037,9710658076549360956812640351152152260424729748411585410246,9637098290587798291611439693848937419611030270546772505800,1897340247425066649208551029232134839379664666056851877015764239956405437797577930,28272572866455713647731408912422363769544326194852080223377451953530614988,380875691079976754723986674289049994325532298761646966564314287949576573367501,421294165647860074754527343994711072541639737423253807271851996366,3451241804987269732389088002004683076444765570938659271797624068027600,1897340247425066649208551029232141781958456882509214689305106049531597186863871186,35450820478921322881997295196656807406864934847939394028255015697201804500,10004897220395611617617442980365011626779103073014723654870,421294165647860074754527343994711072660498912207305576563820737751,22828256823899741649952885956205579295927212624535289059734283505821007440935944205529,4165733054240421708350808358288527651934679175759853680895385207092443,343791780180521244049340572610519529625512012035949082482980701178162195870941,41966069030291615097335704730646319437968737364594648194405332784286676194,3451241804987269732389088002004687064858929576150372908451452752770278,231608916922005206202215701810564182400653437067376068208005489727939611473128,34015257238788885614210865977303186112755753288185301153535719697994790122,340173277391855112942353979328998032505097989304835181985552365137101778105580,3451241804987269732389088002004677759857429745210250873202998395548910,1897340247425066649208551029232142513556856335932944765951294450162173642875122928,1897340247425066649208551029232142879021490433505805730532428881549474381213709554,18335835010627743173451630296676191818835346543413264604189564651263543872837655246067,2238261109695769430352982213949730446501326100631142527644064433027800793346422004,377257188291310623617000081007528497205120269628860425655142188198819948967158,231608916922005206202215701810564316286800371355546756661781484726341071779064,23071979747624856416100489157928237892757344757761741607531142198133541166489506034938,3451241804987269732389088002004685734494871232778200433923614261097726,2416734624242149630103517410560,20609216102643610803790118681294082,2525685431496448285460685862148,34156746505225290970786595963876613,34535439787402737399046,51428270683608850195185535399384236974190179224613088575010060,1897340247425066649208551029238139785659480843000727324494837371836691138399712531,3451241809004688408810298086182953032592376994566154427157876271658263,92085665541178270365921982667565519034531421009176,30830530399284500837718460707812633,252573928623278292400632431446867752219,421294165647860074754527343996044438515473297709623530906820457758,287758586387105632583103775,51428123608934258349909594928575312534632992193063750232093985,3451241804987269732389088002004685735468674502311453076086895891592482,37488324114019323524388,3451241804987269732389088002004673106748058973712433984299511069947180,25962752021863400093072137554736429,51427510514925247562085063549216426389097615454120819161019712,3451241809004688408810298086155723796936414196060492559282723418420618,30586943388243852857990029369292174,256320168604378635092768143,290413121363323477049321842251012566315165123890741465337931946690786706109841,25962752060549764190501019967272338,25962603507745049944881226211931539,1257883702847407281449993221525,380875691079976754723986674289050083686408764488244383096827248954713863665046,3451281303524471184143795218788944654740650607934789396077775064315315,51427510455061044281558513671392143404902932792719055072441793,127329805983589277838132346450178357926486622389882416680844584377871111955795726172042748,70000434619899000866292758933433626409874116452607206719119289568368088242798112254292848305506498047]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1278915758152101764671582842050578672051048949677279902391580230278288266585288197455689936269675915989453707534361592114713136513796514438141054326949439091656558976373723908382085929982496151872989621575811810123879037354098473553021575181968059352758032089600003915255926709529532645563622149882891363074838036407339080811418045619576211591643907096768013774140050017635724783305328398137460887609303904367496071717139283672334037550431346522748494752701939856766885421038252365489981848890062761283745858473554212233953761029263507495495817647620824087689928986200407862240420427690585626411011124195234164070238402816717326369750330738597182712009188857576800691331849436131778828142469031097077702489867403881220295630871756603879073475978785893087168247699066683854459003264294838000511085511099423511634999654129256299298395937983657701183443350631313882685667830628573218395730805020731766907679588862033163017411734670312257067492982285795612510970236141728585397534233490774386848177142254808713347690631433415355881876172406816054323737692328654745921237491669844939186397655184473705548670333833500880671151223064907815623998738688843498270625071622931532180858336918598625361843221051306242613996453995464830597084479241468552057502912742167064599362101654050127287579993669431633393043034152725673368456951390974522680646457761336579256374402423115698533129293825386474302143210528987500374234587358690035245514627254185387445783599275107797899717701012851712437149076368838451822008446102963849257427480964333258878205433945462937711989961727869555484072070998013827938913751797133574951148353416428025042863549279868599826379885075907472441147757596910759964698928688919938009960881943566449469406229536630832585729539237170842354420026193657204769529123807596129093528188848205127715959219952623138530794295029160398458804341581553645958477907985037790438324567525809056274199467782638609125630472449242394906444692547354445541443679691282215117849693095949118591360566061237550016111438777454350556480978613412547114761036816119707181427277203674604080851718696184051507001650080604922919293337848622736325432858356289433584855628173665729492464390672037912352287137694062273643590587921928013926743107400226804157983573515343602297524883089137866594053352550731164388152424819314187901815298804950889957860281694335953308978716312257888637072594587049383478897160446479050298446165747054625775432737528440171930868478604232783019919496076213942912401744768351022177931294377753158771645236764733309548132222634304905141408573797888565729050908151362898300148472631781975474359386497336223616740516495773374093326249993845956409707534349893856939593794798679256273563500440192767906954012424585771320187082622198472837848630114440782909729880454297365258263999337540581859165535816721107416890245690728909207662582882834402068728491366113733790615102574888234143789060964827949166681527528460856263202527371284791985627911518948033228187896431194459545047666086214274975740080561119800619715483074949984440275351665803008895717233766112597467137019569850776409373153148134744227712080)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [421294165647860074754527343996044438772964826618852364645404259864,93547167178495882221706675904440290762969723614746,2347385801311392010981060589083,3050356800613450082207563691549,766340585778694263514598394536423936787171424121304608,168831915257431469141022581931340969506,35450820478921322881997295196656807411519180132669391928870697744676468259,212686865038479993277221117149928273444,28272572866455713647731408912422401886490227575449277677948740542445434406,279812878904908067903166835543838963241,25962752021863400093065534578931242,307095053028193060968609323,766338759660047163201859639821102608447720972189349439,291380788044465580995556928,3783299521305050683868794795585,24339891873029890508270741239019075,297431321127621364546647621,24339961177118580614623372737951302,309521760167592153471825480,37192095100820371060298,506866831778543388396452422387485723420676978451517812218896234060,766331816768990064801405027218563468992623471414916685,766331816768990064801405027218563468992623467656820302,766331816768990064801405027218563468992636668238804559,766331816768990064801405027218563468992623472488658513,766331816768990064801405027218563468992623457724708434,6277844121960623724387178979062585755990354025129417553491,37488107835667181778522,766335836210784841282655785983575179447585716068333147,33797732176031713474140,276876482852898336198145629,276876482906941517497284190,301058836402119036642309727,308303683645916501410690656,280504588657459513487668833,1238086333625758402057611097698,3486192698523052831414101718627,9980015230933755707253020429006436,28272572866455713647731408912422385552936534597340915135241401309019813479,3451241804987269732389088002015596040318757260879503880048971970164328,25070326067008033377683222926341737,6277847120231634176587950777096855086132439104995565418090,28272572866455713647731408912422396444631461869118265451349727348528199275,231608916922005206202215701810564182455106590818132824325182486358125999732334,85080734054259980406329507454762235503,85080734004695224972493117330371524208,10973240797101630611707111811769702385456690801,340173277391855112942353979328998032505097989304815389452033634428253488592498,15543011306906145990316450031469711471057811754474344860176722263425063220180522317428,6277847120231232708729198599679603580740152385440694318709,3120133661327169574698898835775897552979471923304436613863877958605049067813516922,15543011306906145990316450031518841124122377841097774751290274471819868028019556529803,3451241804987269732389088002004673106504640293499515088758380473497228,301058836456188620181386893,309521759627092029003314830,2268149173217211279009762817679,46051902867591628859497080201114329414794117819552678919801207905596520175,6277772272346318882026185750932074234866477548524797179695,231608916922005206202215701811296360554135845092862223436561526361075863041842,30505942512520507894598563736074035,3451241804987269732389454001949248142657550443330047363483340218218305,766335836299960592841284624548061617942436538287044420,51427927389638265715719489989948893596377301687109631073498949,28272572866455713647731408912422396432002254743166313141444829173871785798,150207160407062472076915755390371363370916769508395301522812342660985841208015245752121168,6277772272346318882026185750932071815391272474274130311075,421299188113895081219462570031522566290614859979911161829358057471]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 11239669505509996328620663800029288747680264249744752224064831665775059479134971416579606633049489324815386258317605661582496362110345059284641819819331885361646206277538406206184308960371264659558079485565838798798448384972627611415821287488631264557894914911249336089642113016825155030949674194189287245949232131448606290802404475280316684627763575750618539615133117276760203476777707717032328133244414525264209565238430570125522970646397487613838623143099568243924884219220553601049793692828512428410180880614108631886141560715952880152927608311650094246138523622511407390205764495225537633887021525632075519848897173451570776164308872416028442832401267522178136874445670807344585558441702126642841186836679300754478781548717822787704166675315821420901681060882022747382310092308790944575748100223344495094476636820184744400756846778340448257638316787554753003776277990269611940480179137385520989933914546078819936819937143692215738113889363521561086575305525974858250371307760606520247187572805979966910953863757573484719895363587653039524410230383510356323034423280056941951216761172427769295503181393002201742803769505400305988850881327639565831991887177721514632617754012428437061683826638815995284380155822130561731674415797903897672494829296439062763536153440989403090453062809276091305514843076131934189936068342459376093392393559684071943574312177485492961371706903660490085328665788525296429477801252902852500156128479520293060451197787235048845036803817995220290986747223160084580071778379115387768396171152043232561551571373454820743449377460163121759565901388657978771320950874428364694145688842840445898241620315329798767588822234499366299964006132314402202185546988457489120086829876446320714901544504026136399020719527529409103927039375632382419950644429682711098186028667559617357625792578225056202112774649362435282293015775471827241951134578807195886604017186209367746668337510513590361050095950239365287038235856959311844886634683957388166642878104744132624236179436567561518263429387457299448971143615518135659531241103161668414362546896798265508697145173496617355957329859030571585790508800894040323532707714971353842843381201627965544561762966615802821428112180409894702707424343174833599149699245114566564251316048429865146362120617755363354224441587216811655768714861925736456721484476244670153831633566945176088714618478925456366388100544969097372814478532451580159058002445224887639329466491648751675278324186789877949960003174361348897844324356658493182273889507350342169387739757385676335934843452241635469460351893669612294046718102147690698927198843205725746668791128642364250404020787875963458120178861367592528858422551953523640880145857993288336945372863306563588674153382842981872804976835373037993041323318532222796414551740850645766529503178988530428094255791919538664313676923461314951537508786844019462506103859979968774456391061488795831838062142605149911614664151843854572076561836043223686077919940647742875437527176060015986217802931131663637881088694761369644591080899592796872423137317071042594842773619614965363856934860708835095997620792206020548287212922729731863854598842129845496)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [10142274488417794773575698454853641,421294165647860074754527343994711559527479218629452830768773740556,42076496971840264117934660824442751845207955345844743878005167477297756345,766329623089150254153587127799325172777254937485916348,377257188291310623617000081007528497188768103903680972573064395691006830098632,696981371100481597020858298937996603209929,277154422952948685914143639314405406922,4327492734243325547118810448810645434353671515766666047742564272748760,5621570174266556257262827172987587706688254448048613526835537564711136,3783299521305122719464814524642,18600585601120942587113599606697196462533654763,28272572866455713647731408912422396432002254762984236168494898459308210412,309521760131561158234913005,3644649027093734699704593594608,212686865157380271538707378892490717425,6277772280019336293376312588586135556981432298134423484658,36602375933722696136975,766329623089150254153587246650032162979022447406496017,766340587027840910894970085196674540591177251784407317,766331816768990064801405027218563468992623444034337048,6277772272346318882026185913260682959834739923272206661913,37192960009647294953755,309520579377813059704207645,1897365580478321884894882247523800819860653946546482357281262693843555659178850599,1897365583129023846146048656698838698726865057092130420164587833524285580168182059,20122022318254156095894329643940141,766338759927656110901382509386316051815980521902848303,93547122577010802315852259618713501895358692997453,6277841126611590630887354680016625487968460934879993149885,2990990087325772395229620812223,307095053028193060966250944,36454063258862667708865,6277802215593158053349475635485815497180224559556467112387,6277859091757099369325347965369304386369413915936931723718,442483380261466877296327111,421298987810693689951844797982128490056204997553304079169068743139,421298786796333563124784854923678946563809235156212136702314297837,127329805990999973758041181838998648354715055318421063014379971451327674968797106518014456,231611567853178664805529809817014481004143918323136063944511936725166249654781,15879764013819010938245991595470068649076865535]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2654086088263143535150954749451676327589872118997762435947136817871528572156430981342699873018748162916867946191733237690004155121903757695745448827834419786509800245363882501182383206232515708858342365933049259211044855498461089935619307200402425730294268073484288808877067286239821253510359547192890689659334087860405706504946948235047401372867710574683067607862297827921511455818408155864592037562099978488197958022691741677414377322699328801578159161823764105624651757116106740498189467479655002554492912941677578365522294017277959824852323444284986097101550252990516625939809930484770430177994487517464960908381914047066702886413394286727582043095417595908062543457674068982353242402026208735945047943505948051205266460072654476924617654303232069518629240680160682098415432139761245479666842001710217035218893997525496812052322015508723576067176006026326596148039131483670205690637409786993022538223709037295973021941482018168180479906750616347469909166191394684338106651378728172443791088747419517600164112894766149555890404468177062622839949103283621411546678156174206940288659774460737018913328067428658889636860737315626757701354914099452128614914866702782141692882997599573000200575300311466947116975777837688646490496828982904620896146359286434838423849729028949186413525972967519868703437860179122629695503509331844400825478525873403712993507737410220410343901534599150164465754246911153814783051844446473847445951031783503225957319353151486063912133063056870059845020251979320479851521417736662972454517326924919171644498263408036970984629235927228063652751755043130363188017621300536952224391002070346954974853872036235385122297741924387874355989055539840384844978532201513011867729132058545872843956721833440053626961619089690849684982997494416253078458927303551251262564256549500870581269352922286799576121943171189253696364987090363428606448113174189046314894119962884770051510239876173268601383041547603428432925692943547281344908593409486385433153401230745744452342164200371360045141033048319815382522863059509738679538115233188214460323895262322745463897335632713899375900725513922928579127099100075376515397507096293276733890618937801801736401906724222767963823744576298122193719422323601935008586050380247753061611523356515300584852900171389821592957071707163683316327256611485790835457744524251610857084132498105673196194960029695720290070020692615950849429523205509807816282132021005670775107068357703077578494113410164301325955818393310062952276541856152656151500958381475551886641061899662218897466670844309482364226752516721662434908343213433736250022731775988568636354865963926637738986157110637424979376614605725759498846004186014291848064586422653460954212064303395581333141249926758906058446469065280971080857983303578876287019201875961769172879516703376860698450999294534703077229717385516874752552007687061661231712497362633581296732584663984901308246461854667423292055057450735896111418201790)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51428099097985069574199804441177744666622961189477400788089387,2198811231504868485608413641270,231608916922005206202215701811296360554135845092862222228373702614584025954875,231608916922005206202215701811296360554134515540318159794209211268711886666315,14273783760237689138258588106486316309147040341,766338028150828934434491538087966978511669457979718518,1677075682668208464557948565369922405448569,51428246217556992699530206842492351096304588678461141153495943,6277862087104125085391870952452679577185618735163713534866,766333278270649176434262162534889587058132853693102995,51428123567030083538282198371407165983050023621713596305914772,766340220849474080599398467132836758500116911623519127,6277847119135507948604395339806452657086928093524931132312,766331816768913836234059345135961963360219992623070105,3451269786600415322090985917144307957993438351355934595091914330225577,6277802215593291934057874146879349266169403652083465599962,1043085769645991773024259621776149682303729053096202625291454974929404717247119926791198489599]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 28199113300746104278333141243821515273947369601066939390201120859063319119398667883166346692929984970032995809380277284919896147820479837348020675253168325665925171490239918709476469795782096279080989058425883899710246643437553392500122746854809533370656534580950480571839660363146387087054729975708646724913261713382677596247942755196310335494289690182990757736830916818386344976829650945657385015616278942658959311152072492902899378129424111720329961334547969426424077647596303838235482798035331820444417642905109777610619047938818543834509732956435769860206099751091647863373438839296530680241808727332151404113251688477869493633840506808749420710331100265879604238370211044663325789663803542313179183746565644501283263541204114161591333312927909593239883624098205173944599477655053201486001525394305543403520231794931992527006365524710043892183395311683039042539833225097828827589545115862031846618676104402998067002358695125437897075513791162628555211403966668259500308679715573304119399284547152479401473124774616221668993922419560445988603060293933470786101444979548960706722690372056253684549821022583785674105364892771477841735468818697809118336431693933295173342342117127088130003949042877980630530116182461392864997714064798792773842607195594585249609391223482300936321974310388502903365016241827763132614607486963117266065704458809123025924304896268089467494992855480071653582392123910177624983424592937874611426912446691612013223198676035459668074972822373976297666019720358611474457133011838551962118198587737369908793779096000530585578190859333879102159387444271024392508070478547488696025587422573047280649358281519252273292367747872556028742244192698280567997644587429260964772246702670684121683736860032956396328680924017520980519718170594528875441605378544982988062970618550279574989944497319322278472076911091715976347741839874121022223800861517062970458775649316282505922013371438971353777381799303057416855164073247357968211866912854796343627354973562773475552450065573268242567701045165129303924194822650335066501577980018510741421452516782185284447813284211420673182926260089938196519576966791557360064476981110904179529327667340520980179676005084493948178554972982752431227020156607340400347566703722640037002213572585576133919143064546227600993159440221848735783846123065041576221072563540974101829439693690794118485449122054138012080591869994202472633137210724191143726863961182763470391140938220990272658441724147276809457910890080747470311396480847356232386838704496679840773447758950293607989931929590399535576739741280004071190753504164371528019625758167429000566997567837915003116286648394887185542197330444326448758368270378945563311721872634436417737569073250175881465299829612477285324728527242689999371569484184536072848404262290881589051106988917488810578281790409043982147279284436836063659376)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [84416120086082913803342902408424963083,28272572866455713647731408912511762762956035777937278411979393384588786752,766329623089150254153587127795698395426306124652756059,28272572866455713647731408912422363769544326175038994670475310638958623836,5709682305021128614982271691762444252172270685,85080896392775852466333774888106900577,2367094903008582612568322849890,2971186667128732985179490139236,51428221658717320635830957976141477027524966576973760280411238,6277847114750601563293794704531319749635157337920983284843,231612230528667739350616597972953558738113704868564062949887087756945572772991,6277847115115976994418549054386771358353834183075829136513,9546235140603512557514781541407310704499093713144581396239313449393887483776481669985298555681925,159656301898848418277868018105160959386711368455579928099766909558900830879464600097504403,12550178799409282711742792678895169744315818517975429875064692033654302090037317030723196305030300,6277823167679471108752295793206737802774703339671655988382,70159126455017872998844341213748784133522611551393,276875449727126210991504546,46493614633786224941892904576300059043751069923439020307229661981062741157,93546275148687940996781014475709384808711564213414,6277847116212326267981001258413950705908180867321018203304,3451282953449383292073454212265072694327705472130268479395062747511978,6277847115115976994404591917022302619470203060827108687019,1238070616261937829774353153196,307104349664727064778849454,307104350277328781467860143,421300192867131271400078874713041175588164289146722857187603299504,766338759303235254647121031917727050508475821697809588,304684727750620068489149621,37192095212952838651063,93546096737294462790429550597559937292881756601528,37488252056425285598394,37488252021240913509564,24503517949301797123170526361599166,766335836299960592841284624548061617942436509832723647,32470161148235592416449,11240887867728256740350239982470165299008552131,51428123617916647858960227569691335466162548187126168250760393,421299188506324699217562871047247109658356757340766169911895801040,766338758901761936755240367840528739658004007375617235,297423793991242603572083924,51428123608937547174608492765977446775161884385115032689851605,421296577035843349128691110911054601514903281249090092448053738712,6277772280019336293376312588586135556981504362325531180250,23071475820452495616018005777001480082982501147594551980680699074252685019338580245729,2337507670653596717378963684578,290170532924155007509904611,3050424504739119251528302050533,2832481768008691151386056277223,93547479476062215473532189827304609456427806145768,1450518827664088336321925935138371328390354173272216087269851165908620378430900373587126402285,290413121363323477049321842251012566315165122673271997706028575574924406340916,766329623089150254153587127795698395444364504970050881,4697586920870240277372341745421116640612040656734428378478842554067885348021430675794553566920703795990085053,6277820174524117855063119311990861242842407852466876202445,6277772272346318882026185750932071816424596552103270563278,284125167235591924536393167,51427902869701573468677073404316032030924195340189472746913243,51428246196604905226754382607124325334483955074504105122872823,15543204036512596784065397913102270501540011628684590895186264554287812274510202584575]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3357177869875739461130015557163812332490158363318819887866131205004127652595470164148251929889164758170185281295671864085751884187758807454666604918438891961421280803347038931254402960414780939198370852298635642992635002098017553004712779610472907414847874114312237671411925681167885652315865230242702752098364267370801686439228808475402328120423370380718509204279784485561570560119674248848667152514759278577522269891016763131537012181744469651695547327627504959474071413172029142326611154655523638447034619781702604894965213661960992392507720174937269162556455289447662497126878031346031595573339991390081244929248182270236527832842762026331244186068318038624189990613606820179720226093953044079906259950830017760028582597323013804127389116244951253015110073608510979851999540666197696124253008240803028962170724366096475163419288083505988354904184949776046577722446411241785492412120479996609405136534244928925074503133082768020079772448473800974110977789808237261531018547989282657414521426508237396698981067475848559533415654419175463472193754202051207359807456679615516597471850298562731606856204484806612801201436204404305924414960895655649806904099695915552944848897294398484172899329606198791977014862740147881132459665202157134213295135677937238642753726635382507456076063413920028737791241539723169202474384499213133113381561342438464138921377302010504742533214771298740837422480695447810682544040545082495620916632922610318211883892316552807109548311139302662767979562664655165328918554338234979387750906954274806633006393059570401130094034185811409783274779013045798173883134066108590352228991020081044438906023201523404692217261873386899161524999061977288304518066075059891812503741512455149930654575795124806899523051622620176417061789925883398575704517150773575672383324331647285649478340622566071758510413652422108156974303296799941497369607363224110566231046067039958981561062503361990165578637689819489314245162125673339250382701682252176857383335722861165875183392390079165870752697229689624000080975176183889128910483824647089594021092415459160554061665356840558878409458805230954625061429701099725691483935429556267862111593851006429717011545321189122469782211071772864396479222812672602589122700934049274170566285736422173985434875271928761991600526515059508167212401612605924750451163316821364241850790862702384037892562656380578146017399230140632728807225022755907976493890860539770811382907811605578468195516335081659414064765499313267716258558497037801117388094521654605241749109517900028494592034368886687944739201755999785238411858729759690724601351464298397399965462384591353559631819245973700877059956377058266575248193654710414440711321772699163053682047626658580213271618278930556785488765505920107688236666044154644359230918135665788732816023855418795043716273955567773400295850791008569136937621310175320477232023866318587292453430233634868548769349069450645113903091000294043305742381993907134827040729016873135521394630017175666474602194596307057748798837766276208048795385579568115669096)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28272923439567596836882560528632323095665943368228176215665002922749902338,766329623089150254153587127799325172903393110447636003,6277787249815232064482178019438385447088929233245832494631,37635519740046482914856,696981371668389068341547059902327607148077,9220040985592711020607543015008052318542318622874093141647,19489294665386769809310060803852656175135665094675284191866064528387415852694287400638,301058541308287835116977926,93546810366572705731736411332947928351780757585678,2515722674406957555453932519183,421296577035843349128467989122200005555578990393173627111742914320,3451282950636873891731284764077086229980165292764287411170317109051159,309521760167592166357221144,20609394366009710620387681975123742,19960040339997728289533482445881247,421300192450172743088384783757829873562000335042830463190390554535,3451291176552035799718129825601671723412854498631031859926306174812117,231612230259068272679110200026283407867906764308513599522282931993087920848887,69999499929997925123160209438519427793686518854058672563471449267282115794477872109054015065312608255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 457299797097062475603494860808328817416628212753125149092302368944487090868400692975811560027405995359846216110050389939277103015920323637064858265166962382701244808703760417690013088155568181984157957243704579268827429135302926192494957311903883968203960031236286540735630111501520456785465021136395183995809130962396967447759924171585309572070318135578805936486723039928926673328557016472156370138931891641674034495835052861583153559331087213408462995200451137414817391901468353443258183012618075231668296298037570033774232377198496158234157628825308670697743639842836524139365225804671759544145503704783367860940441150121638743664372112857878568679700260756909958316608708973612866904959008828439020922633184284485417168609773921186020577640962224838352816690716182218182319297539502201415616454642264088915221057870036561079289832471467064756415116424254835718106957595352504573745824897023732250821330142368125897154418901488730169246134424543096953202229831594561614485634978826356861838431923554368583877499078456025442201076756838355304397618585469791960605840335064243542545422710152108939677494344264089543174955464586193815941470983034367613188024213979977992482638249298392126785376283071042020200054582575626706380106905146648507751638025819886323623836146142238697880139482568172329711702112444982272954349885703660309813339398807173604383478293434127495769528766380888218405180762921485303376054557576593334060835543604257780101139668689495308730085101626683821968839692577700756566314583171526097536821827918404872420647286832670596142488584629061321373012483649988625479058909453645756979233129682176691941979078262457755173193496566435877721197218450999863550592259472968542252900786515264080789611021334720825287821591689510532833289575215024869441635124017201914278285774411402286544193157485334092712597586178201079936135478854202268067720700818280909123491506927204186236690309617239222207943869954433682408285947411570621981926824250421736944382436720095885493908497301738604219382399604177851015718570303194976945671458020119949014382859710951450685140375840792406431718005469004798045350747996517691866980623648258667512182298224181446209917723133605672275975205180464304468344771429326940051417128739279830579481779887521504116895818149539741651698659580430236311820903561515511888530506778273029060673066593118707905922571134290469184806442610534527322860346834961556550063556148862421300796770355214319495891220529518935862984451549495169034425279179724307620390151840076930036958215995765259208768151754934456596617263887204902187285928689750759764912971271582602298949805889511003238751484189852266564811792546024491857738060368564029565715384405203178824520530059009319075163222776352701172760189629838559564709826172548309352025385640751201943992773756167930419990246077791725407540902824252891795553072370723290233994292511663841488830038824833)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51428246148702727427781345673563216987548869023756625904418963,189495696083435616807190952993970209792736544849480595837859541030541318841942488489672856,2416734624242149627904492617882,766338758901761936755321517289610752364632510402314395,686226827913397980622903707640086390174692980467790992348025897140,6277847112922297138265707642369133505008324524361066496181,257532193476997654453534902,766332913118279954825451869684913619112094367105695927,696981374021653712682104292167166415257854,421295572503295498856807234717711784432959962225260771853460586753,51427804804964427901620227683338924124701902487036486149751042,1254941490499466902811525272409581428794142492164440323133085697154206864096143036631602741522,421300193038746812848405676187430892595490038063533701109646311800,51428246148702727427781345673563216989968639484657520237035953,5621570174266556257262827172987587708311084945558545279498779351630267,35340392586744238406777330063006914458874060232303827748250143020265816537,1742414546169283596416676143470514222940635,6277841126612571994347842482020808188479102177803851186654,51427510502952626149070306843291869989946633236512114763809250,6277862088932028140561197876684874765086414840264404517348,65773996991490511712650031056627366643918682505703,84416120086082913803378940003683942889,3763492480381408793662777606635,766333278270665515969400348613257257106421349828805100,228514579064894034319000045,421299188530829659537022959006018068324478680360649409169072603630,421297581470203718768205015743741794760431440300161567825077748208,766329623089150254153587127793279803989762279606075889,4449958886924632563,421299992220591018794351039852977059845181634154207754867013075444,2387028893689268060276178305526,10385851615280202795499763614630392,51428123608934257368660470645368007773659530828257946041074175]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 16271062851236135103080249213565064737216846499340015908007897476439490844509817732373913955438232539015454152498372654853680486435825819394939369652999437529360047270617545965735492922221480248737897653433605224705980894500426629455948116867451734253141049350587139037326109284079326774472029373949788889524892601421184643247769320803063324400543817632183204006864508717825192886728947981875805897066926722810378793818705063672351495208339543996844245152523914405413600542365459255875402499146204997627209522184232158747888832490604735943835549576092104494891100091410273264827061189761194161045569918223238950780695084695865933227632473904632249394449838687718794187383502760101558116185244795215312023303904355197366337298307630152697883430449249963452200017784460332336230589758839048776972948626057103488183856722115037714577459300908169927502907707216587180972240011110289441216044103390098039442189783663405185105028146133697759466000959078692017767183901619670475019964105717322673650211237070924664403560120327255533003316286712748804334405447927678173765406196612341258666168642215490455945937308706218822937791626038634298016702872917228336807558826221168867049692887742143217954119412704465658850617550279820726362073915347512940655468627037720241485952554115105107160994109016132163937553685078827519078453379759708348249312130170280841566509365469571202744077625285042327047510934812649146751031738804119078394807090161954614186102896298964625385757510009458758704661511551396251570263424906160177518411548909973479356581851857825981065744163648623509025532453313582535081842728313965331515620403241060710452711963904400277052821171029492697549866164961586529174535141729146945392781302854432251818188069853568204763545215770070007681361889638350451878323179648709687213318663136751335232387535528770946247705913354844390576141009022652714784981175525160176896976379977349500200127528529785276063913337146450657357384736595922661408103747559087015128179615103487914794100009127956502686799853748139675577337515138464022022219071113247120997647325204123577119398127596171127827327140274430903600696091403953560497601292721729754790071503530121360497801493659651543899161001159801621547089893235860165858518535343121013747268275211110844396039056833691105742787637711747816028347387093934910948701241031821500415146482823328146306610552266144596262519691741480077851160187832061590393587963327203848136985248741527882762770542910007013722299742068267007687283227953896129632015524231523787460912397682270640414966101786711299561850583632769677547321281633686735819989167172795899421040624650121303401859274354055932286244944506809506976146576506789933549642140068200700178621505734333972637366329798694304162524895622490338577205561454410760644706465774347674130852345205656412504841585618266522527392952330485798732770250874458083316943732739814491868494920879162725512595523249)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93547211779986279282952958977647939725102142472706,421299791328755676754691012430641359759086453632439756860775744026,28272869488406261080523438061165308668759656655659466886546336166056313379,2198811231504868485607339901488,6277847120962875611647769909907811286964197106269117760055,20284826335856732030056890752549432,28272572866455713647731408912422401889149333129062569335681341283076194873,766329624025797887375038157786393500608084970218734267,3451241804987269732389088002004687730609049454231270616798749673702091,276871021986051799087104746,28272572866455713647734407183879037803856774167731394606328171855562949486,766329623089150254153587127794489469120302735722234781,6277862084181389593899013351336086845075274889043151078302,6277817185024213741897737486383419759965557284225515176863,6277847116212326267966379507051589509088097751382204105632,766338759303235240025369669556530230425359882883711905,6277865077336965855040175138714039604467539593303262774178,6277865077336787449078586893728907318721358406411214930851,766329623089150254153587207043205493782128189557195684,766329623089150254153587207035950167760836556278219685,28272680758904152490341696174758699188070430146149601742899481074262623142,421299991901772074782119252384855758629927916624618992036943446951,766335105147554272628655130720720873504731614716281768,307095494705136548119102377,93547479388928661650430658615488179025266995545002,11240925969380247228876079909920355813499388843,766340952269315082732726915612922289574636934973899692,6277865082451730795077401810904751484238324705081970410413,51428123614922396379478540216021536165135063350515916499862446,2495990593821332564853233468335,766340221518496417281267813770505931433127107007628208,3451241806795148597954186457318199673494013453276417882983376799155121,6277793237954242882551748754165744817197644458750022796210,766340951377285274791501989951493558668702474734683059,766340951154103596240327945464887441735025795750183860,93547479388928661650430658615488179025266995545013,421298585708404659176082276319946943331349465671263144174324827062,51428270734496511757264939636489735001913857838422835753927607,6277859090295017879934895819199916103928188995372720604088,6277799222437626328362502456241375612506173022407461454777,421294165868548412836204406977935896805482255519365823242586833850,51427510455061044281558518324501494365736590788010403679191995,6277847116212103206069215493470019997765434078684230468540,766332912895218057661438288115402296448421669132059581,1897365582135347680980570088187621437801669079873357743879573983966207256179262398,421299188113969911199509365027283283272345102509111320952695964607,421298585634823909434899921284401542075903736727274752605703914434,51427706710272342634903203535896556788930250639017522790417347,6277772272346318882026185750941975336738807492727960519620,51427510455061044281558519654216317498741674926987216313140165,3451289536270836375792778706305998629342174197243659187474508620776391,6277865071854416660400766529188924711549436961081244533732,421296576986788522389882371958416709474605427462354367109062214629,51428270668631381282003079407521418476385359671482895855535081,3451292822056372432586090303573225880075491145396010281815755214341119]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 120642352698798711740530051095811897976833265867952972590636166676517857685328104403550776278667469529992278010325285917134001907028944414038277040563612965582861276632395864151249111336480503728926911779960193399844201879751881374868484006852930919230348594933250546071958314342552160162309131091151676454489724450173728493808409765185438835714022712523302962742925859047029610412691651127801442341928306369762452062801361886431040638811435030059190704392955048953916611351730817490580748416793005669620365600929200511860743346121545930061324733698512906335608705131578256559108566544148012131124688131711562345989835915507377612803164089345056708472820879526526304609922922473426675255034021470573997499660858296277997861839253062949596369378302315870346473626530222383788180358285296123003442523069654727542469024668655598453245995779218250937863352536507919806227378183814257996833319773124089569777313240431373353022023735384468109637002415462439978769198689430109532416140883040368022491847379902560898176664675155316214651469676553733442334444880879971647534730541806891378565688920456842387679900485244846132907901668284355799047016208977498715707661224575828168429731253109524733756445890227434423139826602031457341819836857791745747117859126366622112017834197935109260207676347933051773393231574987400025122257131641165239018600293257708955816655291883837038275903831667285640309150219025432860686644511397403369475526435929677421087180688103017708093182701917307905453505415620531516604943354860599005075732495369191250078905679645628917935951984407692448386133731824595623123356024072538057819478059057471503079798897447581548338773493666143300143232029298644317299955584756016208093032331520721274123621280996707090548003761501317568287762894580938339433771297843496696659637336726161809166970797051831512579400821246417539703950778414726532989348340802956906739304394930898597357261096464906990157342708423337939480912170980540622654569164663063034172607256843554336909509202021391965667944790142349117179646388839980462108255133798058849287742662586177589170708938918559691170476172981448035437527336316939827458686914584610496733545682013917558634215339829147761089538076210189777614856263228117867031716321212682363830539598338729812447931238806621551383405808915593902787719595012435732231163421332884766313716515940136541759714749449844244339337474397781333416845406320703084837557856873779957721057410923882933729554903317699403588439419394970195530796033904162986419617148428671034850058849737576036044139304415778019288611602875642690118065213965189767929766046449357389418503332318195668755106375250918492370208525012977816028428825592264830480342774967381127678350685742935153604816074204724968765311893254434940536478428177308373673390248970177396898050064177981688980489111050907414664366173417683371029215756569789372835532028810658012756225001640244192999465326548059251778104138012963414460201160891105200003969583911541327198067007136342584583323466358963349726721687213452311610169074247935248489685992236)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [231611346849024090771648004597066208614479107809969902245946860888547004793859,28272869486759751917142497964477928168576045221476809205098725425435395076,1897360152724138887344128157554845601513995905700517454562641705042039440356688902,304677201388963802079970446,231612009659304668719000080163432949011522647870077211075814204424652242306315,93547479388928661650430657404496143930379002463531,305894244352561382026790188,2831116606590828350921665657194212535513031380160673189633872387317160252882044209,6277817183562578300095643384440885712939638374400546751794,301050128710196735666799925,36750094003724708791606,51428123608936085672971161863059243090329168102095376757310777,84416120086082913803270827221932492090,3486193909219849949115162051900,766339855027875598063139292694007726291447456411370813,1219712916790592719588765359181603856696642,51428099029130804302450943272248630402385602896030986436101443,406215605348722648052942148,1897340247425066649208551029232142878396976997850865829458208740871805560033166665,957902529501967630735922930006998645495344175787296075,377257188695762480372744774953048948417151131394544883325668585712465170154830,1897367389729716217960435740787512852504696138149171216736740667556056534267217263,45941474975414544384277115067464425553838963613557541496979780228021536112,20608800148741796294278601108145521,51428246223543303406037585195454644168688057261069103715861949,51428246148702727427781345673563217018982858921265421614335431,766329623089150254153587187228909539338867345968088525,3451241809808672358421721151645037713591641187439295035155934648485326,51428246148702727427781345673563216987548721377790423997892063,150207160466381496782370017829590630623237253980620981548863958087556488248321092000204264,573444106851771039050744953896600691112768638386592437091968397574351090502542065206147853959385676793343]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 29916286880557383949951783471729982153877301203498677517709076795577091784256698811566182971176817187074920386555990804924190742438408849890996424427836906219717501134794613363921554931722211491931806316295015200547325022061385787011926992248751878784634538693423964240005554895446079663025092918113881147214668302351700516277441462624027505936748258173002565266253623551376095168691017744330737538140758457048566263375629433058956192559112900386769969547962442867538416120285816011949261458005679786005767578174175794111764021541615619555745995208375094024722608321955936410000814871525184425365399038979231341876207237042732482384198925920597442074151562951101457868758969214627221308763371727276821152774081880101495909460494111496968341473573106280205492165277767563049518485252895765827265796638858696235117304504819700824040220264124148006904271537859722905569834491322700982447256229525839359731384202210992115542845879585844592867947352135846212684799355482305280222566700676070400530524652625725488344159595645348845558377057570127495514100483593526914658103555486837412403732092916697011929273826305450557942491102600083247083639396361428385622482250082873235568773539148537202787822338352573912162237882367275871950401804652910188374240965503439106893883580697082629073608230266892994832546098613730937051067526854709266345390112620031598049920639349760775060142221580530551449534621403618422447100489251860907580911380461938497713271838938898467459164314442159202051865494149682244347453457543549260027536955165407061536055566923516718636433991802298231645104522021756237824818588860131430367105747026878591194857887422413267879353626891594517395950374696051590315937944506731624094789675453408184433804384478828771535354546971587210782525637810983146535235995275001300684202700486781886881368490970801261858661395418209596538653550484824951625525417812849080785683895238930945083985186073348833123602514988971224407409185982377659485534184107032066762109133539422900386337160844107160105708052940005651556631404046953063065283927823446300169542134706544402435340797850409447426131598666660041925464971011988592980190760695510787795281526283670827784936230285430723489593894609787874250431795452803318988015674347589564633213499409477529000349062795053256930179111750971614973527041476167571821737606356636072526806463811933537246204074462144068434985452843819634316902675633730092347728547956485626487962924283262384133718077718343049221743012177162987962031200089159594386726530717045591004429342199588762484982384634991026616342660469356625494087649439338358688622572641870733541200662231274445935980717927343126555363087163236705082637607109661187859880901065232301043701414070484541091423235126757382120556223785497981337714513766081998019938417840546317859463183626008548180633991622655911489604269933199740990432583766370798573289835662629542682598312526647458171133621243793)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [93547434787438264589184374333059562536689250617089,5709682305021128614978644914303600364648154882,93547479525062876310147328566030552926573437404968,6277844119767835930719355550946870513846761650493145990972,93547479388928661650430657404496107804824960255957,6277865077336475064419241597191847314405438945442493908991]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 42621618008219681013196962210831465951827552307491145191854524928216609963667994287236989688662683294602163568096551554233149577820775734407598875262236687430418872330675393645669653422781719366568648496344296432081548939625025184069000115779728055689938127112990766330741283796384014070753094054618277463954852769720576542466594662782725479098560539117696049906346308127954519171292420885815302332936353910166925532056262138418334645538890765473173162698527686575406908829625188549310312054524989960961124312529142197232159326712983034368743355276679339309262979408865346946076801839237831758866878113366291697814020150460343836484816093047550318027903544427078050724911734657072174628748541653805324998250805862943765570132524611727629069187413644882185911978157686764074624251006955362154235215111486537540852631652812199370553970922051783365411621697744483490700442802680435039788890410883227063514299483945292154254081553925591608448637172296371692954001048441283376912757385032859147244373210601723347244021778102877844097188485624183942450184963635938606944650391214930870764431900042611906156671613300195084553757032062250527532969954275436198758772652685352390102123662442489441508438920188402581964700249890700254637993339688894250393615048264937422096512725451099426263897600899637385433553267467738795156814787417885415422658061788766998983427562500602743912200975992807236951473458870259042951283198935912618923908381996151363627510800711317875711576590158621765718551977193676620685949787643241392739551654325539263795643366019654014663806435354902720939389856377696216778566196517797112699999264186962153923103876839242078017603259060133684205283750622411136714327537332766956679420587732848176383614488878979130238342681616766269239726736000253627895465667114850281959101287626499879207876925388056830695494392325270077092460395021312848908234023742859670061014552946418651525749024449161625175716463590715446226007086022891475345161803957572042044848818889828371109104638853537133349123846923162755306580890263282706122582555943717496406069252189877658730589401867430020750451059004236127089998239862750095852085152265092263785475647626648019186901447922914700355139621804157497632619087873441627779692898243134628597483122600639170684889176188315061222041628242399025985601397552618080344339301714036742317986707423028370270437587246690098981055142498688278220326736620185851358447838550939943939881644750937425479830202909928690872813634621304734469738036053192353376841972699888136297014091648537170701342087203668015000157274915465246469240973617768156846370900572861541933628965392546045681423608781038177570614686616056121155618988358763389620801039840927774337334238623692815137548310676311366368987483936033678159863488511669299842051093228673695923197122680778688967396062887758313305374365194426402218515776272)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [11419370042593830767874836108947278766514915343,11419201241271946641111182090539872155591788564,766329623089150254153587127793266965380157148729690133,177062615173190950753306396790299688766278071198032096502322554508172560680824714360965295,16173747755952657807419344037837559176437202099463455560164704706316616959142548127977604013313033415043255384488148543397730472444905654,6277844119766943884576531161163160464209144088074172778998,5709682301696273456530777796160423772669626875,6277844119766943884576531161163160467603344997636730276348,18601070166536049545229971162795426769836362239]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 9467350645296244746264577965111311801534959390596477394070555434442561294453117327204418060737123218694404402749005984906180461741668288134490090330268955404240112940074083967351644606948685361733626934478285252186980499255407897143155694532202115213428564184725045952526843873221904282474821269414323136288712257242652529984513934921234130202702189000284626147661860552821647168836699808810460272541322772397856710682055105399817117196793375003438123900772469209874068330136052620437105050517129960331212089722396222903624341337870248660009546711415589359481051832545204198788483018318572398635766095953596786624588448958746137486192152377322347707731434280945949157305475292116679716577642970401300610467452164846257947001945389069686497887002596303127982671318520794037975280066768050760866392304735378044808529329505274356263816531213326450240007225993821089467421440044215842742790857445932017711549087697020932308982550335479906181549715596882691931175007036105484061783013374980023644778299750258971726347708926469351259923441400728771904853803091629424251303437709878011943252556419762842053330405581942513055027653134761738672941360484837461938787078549947280852182475429906373543006414276457860676513338670794732596708066321449664660025745050318391363415392200406028252169183054438186158339121982435057793823964407610654218995075833299703826206570716109021886928953644705418067594968135515860401475399638972280023287397622861275964226087496896195205710710378990336762975817728775761836244935037548448313573990952554445587437563430750729045600776383721295357621624192598707887037862523854426303390162527830527413276658165663399833127467065814936613334084163633548898453077391151763458535424495699962278031858850579109081653598835765141040303004092732471590194963265413010727050832856238799830326242717288511718716729958970578780571647413603688456283013245825719464008631859600550028123427153016306768458171699110810320692954943231385451675853692549760426540024394690999391840115579140268620844578888988742621163057528241431737881035081800471186567421366915468168303748513860933044423540499951626012891984261915206516996672801081102525554987346027317184399547913589869935247864464962896038841888644460116615257040883311249894171656379082508808920721760410827846031450149603620641959118573600064747985188271427841335842763746876430170414902337591951138892681063646914016495649607090837674040030494446090865655284924975005743044502613879386722793574043761609274615769833702156190812147953493353399084151081397028382363246457413598665573957974638722326121437453264831037402054839021977493678600412195433393031403992726482371377814958036832057649988484660918776830219156341557318741006042289719061035615192112412207854268653648984154166473949315924213145684335298513587408109572060336862096955011139973460892605309)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10304583298561663656052465455254022,2476175087612057426159769209361,3451241804987269732389088002004687065995051497694805543121650164451861,766338393526238267160221089009174860777168141458623133,11419337375486606357782343624984965331530730152,51428123614922396379598321603181989170249128851783287724853930,6277772272346318882026185750882548161958428522148390816725,6277772272346318882026185750882517941026547462857697807328,70000434656565648440313508486265797089176713609472994110373500518714168131181516203140699606412446696,51427510526897868975099820255141012572551063750132327314115571,21156333206451449006835559162217653802178096580943105761799771806706165110858094932212414711507551458668795259009740653448191]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 241554103179561091637377177737136414351334138822307589173168968728060934730028746035152965186937469330868729322846010568986117696771752168883674718132213526830510475417985329863216166649035617499874074133657063579753951292262305954435340785052394777453917543005565451102661148435478352278718616661661902363777260481209342824365721132321180650628686772010250084821481017287180401048622069525597866754048608041176997921421155945052591568655723027454498874558509121018212836521538040089618001677730021401184384213806430466026867534398310666775358144294265559077573027422007661604379677667041956068919493021283316864670784871918523199387716920305195700509832761748083411031528907547146799342027657832329148550961622179721182826653100485516464745553111181945013007337099162499388583845709931450066949294164334749346862673835624660933395926102464233377569675705034735516898016592579335774385166158609927536682366967040187952154449685541517550836131582200466422813083708962284374973323891409576837900617838495396581263472730103193808511554965836073061466941224301305112487054127002006466792176442272124934848146498491693236112747378110364263528118191201938158374816483971496545648310113305100131687736279004857151631255935713712354024323423693807630093955349326069590662849727899519330007546316777740837813829985400797137909613447470987577164236864641295496651233091101317060585525933545719636000031381723176107443426348664769350111134483086131782907567766387853239436844072370244568849592721666755255484102180167883065346690950277048445967183489225171957658491294315161794110993372893155942580400050140288561810189413322229105222402928807052407589239602181342360674635677233304392553919013869251048525077687393115321376300204604543532539318254770660909049779989357210821158803528301539169549628981644332738104150518257524784200253208227213468160251651812361455017574997626428190361010008414485690185195358850909706811161264902422158298262185840603110895405562308804272979937335105219752711788612767912772096760166579159373815940849710441680586816292183358929149877199890265003717089889823186366979115690740183890632050248165630454472718191694235867214012855782043869103344095651156664161877366355621370940035942152224863818329666315898436185541485255243600914388801120101207930256899140811029373705475654903571402167849245284104584365048113000420666471021863333724857392706240339752776421618688270668272946184595048396104446392512118857061286739170495554972985084289423320968503680692228293575260354834329179177382024571624387584629227188888600113631096991162960299198042351709313686990224171340834493138232547727633191178253666322678123573222569389897791671962882147091505179909102108339177288659711873354750816128949976661278925519455366640342703549343843570555663094912982273738277413695001556814669)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [295011698492808666714131848,232141652212086035491474825,344690663193315443654120741473835023121385428553634290301983792947103720361354,93546096568499786883982809732103176864689187736973,51427853829844265804845988029118967646503024908903945195507086,6277772281480837930707215506789814344330783510493119401360,766338028150943271303781265996901389445361740180540823,421294165647860074754527343994712614311829527251483895902229024153,10385831793732907764429124641901978,6277832147146378314472252565114437830620422041247170186656,766329623089150254153587127793276114965222108056276387,766329623089150254153587127793276115577817210494930341,470665730904319989100602744725073473685158727433985179580665122214,766329623089150254153587127793264308724740360092765607,766329623089150254153587127793271687422369848208444840,470665730904319989100602744725073474012017210504250078938161270186,76737569385639131976010716095041396788376367650991363423751595,3451241809004688408810298086155722467302532537002485028724589230050735,1629771031056213374900558980366922551071154906217928302802283805807422306648973817920606391776,6277772272346318882026851500933090727852050464591681179112,11419201241271946641111182090539738015173201402,11419201241271946641111182090539709427870879227,93546096568499786883982803685701497795901073411580,5675490067600857536852161203161626969658319639665772701936615301107198,30911660003845052067153563445939711]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 186559663985455296460560523848043860332438019865345029979362589254044878365881698631058057218046476055621464450915876392346242928273915136879504388501805689587643352228180900952730666081597604072378464264911909432286570855329940505391729643097863330932200629820256400597317292991526285234498573852884940343967619628291373890601439382657612705781400223474673046851547007726947061348452669185408917413572138640925495382494474077119859861561898563731581797704770505829262368469111433436517251842415113385170882385364590497360138572757123506366153642922314896557959665997301377333835709951068144725302280778492963610686350131681400941668421177295401715768174429582100140870565573259686178592404977386935300159269856699200529202262406025934504644954462394339921287642889640693423631703687893429765962985255359223499145932798403937348798305830062767491967507022603057768812742628766862310543567017850881769579564087453944792143217304339532788957860072041185075800323638237054216602455453088184178991127701730854197451851097428900836085823803492485272826207306671000118549188348579939195938841186536335167319126630361324169536119210155877508572145659475460513842711564269716301615971379105086616502437397893471599427226684368028122491639380721613446924761361529605402420895541786825985185704065511633635287953212522825636126099262834259516188936272777060806568302396973333539660196754759199288887960739816912107843494617450301112965337544795027659984077243060293405599181108443591123794053791448188723157843762827767916018227250370016102138406507552356192937314677506082750859280792537130054160635241523515018773187729028584161332967349028903558101786815522269811266833993064012983268313403354806779806251727412630834148742356603413075493870130474111376924258067982842557037003168086985836009367991187627556224039098591905935030152344075228790992463670692046886573288078759641604199046827132002605019000978910252197092600820668692689701650188325475135691019734566163988511967164057397947503250952175945636274151215067112212211217619033194568511480503937316744865810023359020927648488279753256456734118788374965337682763388514617472234903856533441344660041815243455578204004972655120736998783135539757007827290594217846815433608543101833733072468019018017317016714731186379925110094339141030021435261375983435904298364285228036690238610192015587565760279240268178783103409264994761291417262924728790503216643700921439983798576207301551898507752647922772229228140201297431231539637384405738723276947441577365823205768141543434971169585631864004332650181053952043612681160808992026126404803334858191247110711059334397727049555395570839638174258125757540085541053372810793908225193707761911736912349209826253307396847070615842153858636049487590635421318028655801630259143188282626564181171037292899670651011202676318436798482287798243208273949862082387259648801813787679450859074915852584646266113001272836103486589657998207066116152540725433486333522385461443753255668922991296)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1393945464022454423963767345036583744327391]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 224 s31 19968 (Replay.Compact.unpack 224 19968 122027070237248445473501912314456708458652355236535550091436786406234493357602484262693735480820746004073660448828685916452720668436222064339131829665052912462104288676039277971594733424381378557630993295449577090688167705879204141427274256788201344393610867964530022464294902871547376329099767799715303359010210531332543108094869528066487593229456700036310639656463394602436216854171331476393787955525906478522271327306680941038592410125919471647235672911695974727876952068934659163271940977240929147173270890218252925548459196535262679209200837077399351665005619281182250425536142966139913160536051522770561971312491581424153161274766987750744886023349892778134462320897864403235788453188572533936955932594944871383566272008600511692363087278480711323574716511737013838634232623852079949998344601164566250698208544117013719145471569325264252393705954690364908031840498741882776810202150041909905027322265188603874672285488727982114406527939273023607380684156464196481013652204732333355119771059345577776224020966210695472392311711548818744709394084665599529554712071486159446618116635287514865577421202560028466092700191733751227403199018449669879188303739681545892037564703694846726733092944345122676399011004382403824323461550691085739459378805189507340830794169420084097697203685293)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142097991784397694225702430270621140870183911896362234085900288 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20191
  rw [show get s32 20191 = 115792089264276142097991784397694225702430270621140870183911896362234085900288 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have bit8 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089264276142097991784397694225702430270621140870183911896362234085900288 : Nat).testBit i → i=40 ∨ i=45 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142097991784397694225702430270621140870183911896362234085900288 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142097991784397694225702430270621140870183911896362234085900288 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142097991784397694225702430270621140870183911896362234085900288 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
