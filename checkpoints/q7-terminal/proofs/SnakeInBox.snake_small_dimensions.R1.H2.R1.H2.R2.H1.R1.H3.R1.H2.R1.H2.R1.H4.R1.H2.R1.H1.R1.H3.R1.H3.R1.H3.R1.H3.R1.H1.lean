import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 39033266823171) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)) (.fork (leaf 110511187370117) (leaf 110511187435657)))) (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 86321394720901) (leaf 112710479126669)) (.fork (leaf 112710479093893) (leaf 112711552966797)))) (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 96217938927759)) (.fork (leaf 7600842271574514024582) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 14844950634499) (leaf 83023128322179))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 86321931657363))))) (.fork (.fork (.fork (leaf 99516071190675) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 7822230218758660702340) (leaf 1237015))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 101715631349911))))) (.fork (.fork (.fork (leaf 101715094462601) (.fork (leaf 119307280507017) (leaf 119309428007063))) (.fork (.fork (leaf 101715631349909) (leaf 101715094446217)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102814874558611) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 1286173) (leaf 121506572230797)))) (.fork (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))))) (.fork (.fork (.fork (leaf 52229017165839) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 35736342732825))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357631641) (leaf 123705863954589)) (.fork (leaf 88521357598865) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 88521223381137)) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 123705863905425) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 125906229436579)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952419553286))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))))) (.fork (.fork (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 1417261) (leaf 59926672416811)) (.fork (leaf 33538393350181) (leaf 59926672416805)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 61026049810447) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524477583) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726)) (.fork (leaf 1450033) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446929)) (.fork (leaf 132503030849709) (leaf 132503030849681))))) (.fork (.fork (.fork (leaf 7084346957107568115856) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (.fork (leaf 1499191) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653868811560468630)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 136901614297241) (.fork (leaf 136901614280857) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1531963) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 35738221977645) (leaf 68723839311925))) (.fork (.fork (leaf 68723839311917) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570810909))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 1564735) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 1613893) (leaf 97926090784102505085681668)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5839069255)))) (.fork (.fork (leaf 6912811079) (.fork (leaf 6912925767) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 14430036103))))) (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 57729259987013) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (.fork (leaf 128107668906183) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6107537483) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 51132727140427) (leaf 59928820162635)) (.fork (leaf 51132458688581) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 114912724082885))) (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 1712209))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132506252353681) (leaf 63228026200147)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)) (.fork (leaf 121510330785989) (leaf 9003002018649834406084))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 48934106488855)))) (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 122609976631495) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843141784) (leaf 52233044189259))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718605853) (leaf 68725987057749))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121517887267174711324) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319)))) (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 53332555735073))) (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123709890961617) (leaf 123709890896033))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228697403427))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606435250403) (.fork (leaf 8634112179769926238370) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 134706081112293) (leaf 134705812644005))) (.fork (.fork (leaf 134706081079493) (leaf 134706081079461)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 128108608643271) (leaf 131407277777095))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243941) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 61030211084363))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125)))) (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 130307900350637))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (leaf 132507057627309))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 62129856913457) (leaf 62129722695729))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 132507192107217) (leaf 132507057856689)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16846348531))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16309313747)) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775325369) (leaf 136905641238745))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 140204713140467) (leaf 139105067229419))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087)))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3178761) (leaf 3178765))) (.fork (.fork (leaf 3195149) (leaf 3244301)) (.fork (leaf 3211543) (leaf 3277079))))) (.fork (.fork (.fork (leaf 3522841) (.fork (leaf 3277083) (leaf 3359007))) (.fork (.fork (leaf 3440927) (leaf 3457315)) (.fork (leaf 3326247) (leaf 3244331)))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3522861))) (.fork (.fork (leaf 3408175) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3244369) (leaf 3342673)))) (.fork (.fork (.fork (leaf 3277139) (leaf 3391829)) (.fork (leaf 3490133) (leaf 3178841))) (.fork (.fork (leaf 3178845) (leaf 3342685)) (.fork (leaf 3211615) (leaf 3244383))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3309923) (leaf 3391845)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3178857))) (.fork (.fork (leaf 3211625) (leaf 3309929)) (.fork (leaf 3244399) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3309935) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3359091)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 67)) (.fork (leaf 195) (leaf 90119))))) (.fork (.fork (.fork (leaf 1138823) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 16912539772) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12886040640) (leaf 15301959780)) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 17046790270) (leaf 92368640737296)) (.fork (leaf 98965710602256) (leaf 92369177608216))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105563317338136) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 138548666662936) (leaf 92369580261406)) (.fork (leaf 95668115193886) (leaf 105563719991326)))) (.fork (.fork (leaf 125354929586206) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 105564391079976) (leaf 11274936360))))) (.fork (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 98967723868206)) (.fork (leaf 105564793733166) (leaf 116559910174766))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 105565196386356))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 116561118134336) (leaf 123158187999296)))) (.fork (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 139650862661696) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 138552693194836) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 36 0 [37, 44] (by decide)),⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [45, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 57] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 57, 33] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 0 [60, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 16 3 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 5 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 48 4 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 1 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46182978195466,151736094461963,81369497767948,151738241945613,362875617185806,433244361363471,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,59379802542103,332092513292312,340889143185434,94568470122523,367281180872732,376077273894941,499222576205854,376077810765855,499223113076768,499224186818593,23356280866,27651248163,27651706916,57720213542,62015180839,62015639592,57718050857,62013018154,230917039886380,230919187501101,178140479787054,230921334984751,459649822396464,477242008440881,512428528144435,512430675628084,24430153781,28725121078,398961164933269543421546552,58794086457,63089053754,55033827387,63089512508,63086891069,34536232497912903700543,204530908565568,239715280654401,204529834561602,169343313154115,239718501879876,204529832726597,459650896138310,521224621297735,486039175204936,521223547293769,450852653797450,521227842523211,486039173369932,521223545458765,21745864783,25503961169,29798928467,408630210234900743977504852,32174977212080062009429,208931102888022,195736424386647,477245766996056,490440443531353,543217001664602,477245765029979,490439906529372,490439904563293,208932176760926,490441517404255,486042933760096,486042931925089,490440980271202,490440978436195,427975384820241810414702692,34536448719079703908453,244119770468454,512434434576487,525629111111784,543221297156201,512434432610410,525628574109803,543222907768940,525628572143725,543220758188142,244120844341359,525630184984688,521231601340529,552018464051314,521231599505523,525629647851636,525629646016629,516831405510774,552017925083255,31947657336,33021399161,31409672314,31408623739,33021464700,31947067517,31945494654,33020809343,33019236480,26576785537,22281818242,3664450022650534889795930886275,66311590020,67385331845,65774129286,65773604999,67385397384,66311000201,66310475914,67384742027,67384217740,60941766797,302267762492004626020765838,274910391472271,266113224183952,266113223659665,266113222611090,274909317206163,274909316681876,274909315633301,257312834621590,257308539654295,556419732115608,547622564827289,547622564303002,547622563254427,556418657849500,556418657325213,556418656276638,538822176313503,538822175264928,538817880297633,279308438048930,266113761120419,266113760596132,279307900129445,560817778692262,547623101763751,547623101239464,547623100190889,560817241297066,560817240772779,560817239724204,543220758712493,543216463745198,279309511921839,274910928015536,274910927491249,560818852565170,556420268658867,556420268134580,556420267086005,560818315169974,560818314645687,560818313597112,552017925607609,552013630640314,4107749085576597692,3723878398533908715133967536318,290175846595386507745562816,295012731564574974149791938,2416686261896018120986900336835,2476109802223759500190707257540,2416686261896018120985826398405,25962752021863695240977312612389062,311907879299243541086212296,23909610725211147210953,2416152779,6174249164,10469216461,36780085455,38390698193,40538181843,44833149141,3490025687,7248122073,11543089371,37853958365,38390829279,41612054753,45907022051,116561923903716,116561923379429,391704363136410020340699366,31289353326164871090407,33650536567599693697256,394124871286943072905269481,33945864629959086248170,200133935993067,472847183614188,481643276636397,468448598135022,472846644646127,481642737668336,222127925072113,508035851194610,516831944216819,503637265715444,2525699939344351588937154498806,25962752079892577304348280902127864,25962752079897299832976133247766778,305892768649057683332468990,257527913381994995692802304,2079954478262363281442927644929,111947714818,25962752096817538851017276966015235,110876397830,3050432971794649084212494340359,114094936328,29856974723800339790458176694391049,461828554846805744978694411,461828554846755158853521677,473913975381508598435877134,2476177510334555939557612818703,494455678061052546466844945,3723878398829110705291095970066,113021456659,82956423444,116243075350,301056917940763964056211736,291385511383846930658562332,20771653705709708026163038458679583,85080409585223917500413821525277937952,102823137571,102286266661,113023684902,2436495720376259463441191375143,1881891329073827361540832792872,102284431657,3773395991840173693419877044522,696981374102783336584288512231770890441003,110337495340,478750269027835068952154413,484784271504135513069195569,101211738419,37783490022612003590455,308304126367774272855937337,2198811231504886504404969623866,2535609513438380717716632736059,37783417958417406103869,309521760131528172886528318,3783299521305122794240196153663,170161387127468202615645079795671437640,470287788290532664729211210,8600633083084023788327799076557133,470277161668759962972721486,67797605706495997883648211980384342354,309522645683378482124132691,301055294375075096216506710,309522645683402684265075034,302266581756288517379789147,3723877189608053071708579172701,309521760077484981921517919,70456386216624327301416111297609929056,461828407236833154376339811,3763492480381354750471275680102,309522645521242297663721834,10304702164991478401066422056653163,111948763500,301056475002715806500065646,309522645683343297752043887,10304702166201142054406405964435827,20771653702081897369456455469699450,37783526058004213338492,102286004606,111950074239,4129922732009881355041239863680,102284038530,309522645737421677652578691,2416724951802412891149093212548,308303683627891108053062021,301050276302176920407773574,284125610047548079492993416,3723878399419406515654096589193,308303240906033340366393739,1881880445346907620353327534476,32616672055589132177808,2079960525695456527984223687057,2476106174708268746176029594002,2535609513438380752900200042900,34536232493505190302102,297430878405763610013012375,3050428136091370625695795515800,3773381483992360453135567819161,309522645665335495506235805,24339961177118580650671964993720734,2436495720376259463441191571871,301050128710203330052002210,2476107384224474260748643406243,309521760131528172617109925,696981374102783336584288512231770889916839,37192671561568915329449,3763492480381408740881655828906,302266581756288516842918315,37192960000856571285934,37488324078818037895603,309522645611314291016176052,37193104116044647141817,36602664210315653419452,29856974740725743986936139547644349,696982703330798953933988280747377105998274,30830530399284500837764638853992899,4159629665732441675994727584196,4120019211105230444888229417413,301058836456188620449812935,24989077542822864908519858592584136,3773395991840173693417729036745,70456386216624323759461067773664432589,309521760131547963826409934,372358007887384040822149584,43204940494870398008804077117526118866,115170382291,461828554846790351815905749,3050356800613450082208637424087,3783298311641415349487571767768,30830520495764186554687255288386010,116242420187,1938453072505124126963317885601132298506717,30506011840789780536677421177147871,479948568225676996370371041,30506011848043778176238361639555556,101210690021,479958604479581744309408231,70457359891139638563532955323616924138,696975387951878086046353748768250269405675,3773381483992360453135567294956,1938453072505124126963317885607733932200429,696982703574227489305465605738508566008302,30830530399284500837764636974944752,308312981777792938081489393,2535607095586705433272448356850,3783299521304960605267365433844,114097164789,4209150892753042071183292895734,696981374102783355927101626065835537732087,2436488466673677722497690833400,691534197451419366315262964140858274222587,1257898213499594034883698889214,195868859424670205243167231]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 41703654086706041396051456286012639956136231541948118604940477848310896316102110308223909107267751973931655404255192546169047747384280621705672539873266253220031814989309338331091338679801523799625516843565433942748545016392321912167101396777511593872844372354274866593071933368357035802464436539024904753344808277410880440819675036406659823437778036827258956714619587325454989728480348875197704045658227257646014340499135202709501452407771266111618830205935437069329441738409293605821231591117118650938368005536542090268335401620119726593997955532250915054269107308302551965625573879265959616817569950433859311561769202919802329749540667861941187206878068625612332335368661404915512166208350695151970331153546401534474225067034033675082670629502407727287652607012969162484068305543005978568960282939579905009836207572164378672141955146934182809503067394732740422105411274711694523144370346927657878795285875760969720455791683343040723879012180881849779360308241954738267571429366086634260890292914212714726370776254784022934292427161134461487682062115675055158320105910442694672220978494836053164261494559679518087084141101755260374758225191328853350649365788398001059291452755450411102885779265553524538249924048619421648704340885046249171416324022498029463726259101431222610488641893657482175735161671248699613336478301731949736395140953153240871355896776492034650452159833903850104718246311319359665606176810575151633227200953633351689950599176472213557787937430513346421192039963573968035470272848405256783021698910344247077404729656338288476417411527748742315725173057766815981122761579368335234340513447389576257869799112111424454889750973883885424133229260305025083484884903771531610897544614876153801405770218052068846602176944003057667381382518698978492877666615206074532206813711609317691003096029805875338999942719865094928692362153650452542243488582500033982119855020462443746691374042169697513616823172931941761241973741099979315334084414062734623073609946567517423891383482224145753117961814821847372503425865086166412852203422126418011631764269922176197789101719379752332238931389029540099203250339736086029895545398639871764545397635303252835058903731465171958893360803627381143700684775406961324502379833325148144059439329116337027735904163295512021542762660018762471255742941674826445452769502798456798848893899965948853791034053666301370354334605004341613203984471420886612992481984829486053214273898475787464689261558654911794810104293901519161929127170762382021554164932748363172021646036467106608374916842143670249709311779469210564124176481664504236795309346464487471703732382842408507106242874172969614863861946455444052943535740629346892891639977653762021959016642618067444308928379650780358052625092203924108057374074181710982691711257829611109972230268840389481486254408307607765076521391396666521718096554859728568100556752853726728258879996807252109620989424624467404945249868150884298102421009974808324117991418897949900961459816829768366541470549825541186733742515040499143462727532824983403504016228464195641649907730825766681225870887482687654303533321167742269644538453491256883592607993151787690408999328699830950771623535155379537661816732971072395933915848508855725207667642353301768053392891333465387647178979476464826572398172839314479189067118643262147116860332136415972675028084156952151514342865777577479457812880458200202332783535497663913350586798435887669164487661774904741655479456621541951356491060015759034001232336205620332942977929812022889295363815095273104671919497258907861225219391131230002735971157736271817462170723495075059211904322172162792112152037939836217072648848800649324487467457881595264465544715528508244717688870872045246455384551964104885706751783299975123559455829839579015225185793153274988693976603315180021674916983777177898934096084560237022370822515236424852339178247895805004713693744427318787355655970159623334131970305439198325206966981387822436033123305917269626952106362763498186372138386754676161129708695888155215435035890548309963937474662992085564388721714749698445429111081271141406092779239044406524868097503812426775203570028665428594542001325307602461227816301469507332327477014930699504483343051840279127936758495464680409540312722930368773076748473037392509941214420569341072069110076232812974349102658282250891129301586891450726112334709762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723877189608053071699988222464,3723878398533908688737902825986,459410555597551108461859333,3763492480676610742045980365318,2436495720376259463445486866951,3773381488715303467134850044426,3060318349957280364977865232911,25962752021863695313052498836361744,102821302801,2060125676673734074760981287446,2292419178002394448254877134422637060821533,25962752096817538850997489246409249,111947452962,3723985993964926174641589588517,301050571432067701251183143,110873252393,2505817945167323387350517879339,109799772716,461828554846790343225610797,4169536812676645655884194386479,309522350535497504375312944,305886274800611404637606449,2436488466673677744486849548850,372366714822651027402134067,372367305118461386107785780,3733781910583041515824864039477,116241764918,67797605706496000835523644320311874108,309522350535497500080345661,163514598081719703039442570109407990336,34831632655246777520706,3050424501049698372594478256708,111949288005,2466271563903663596975080739398,696981374102783355927101626065837685215823,83086648750900355681845256572353122897,489630011036498777707057751,84415795448678549124482310457865507417,3723878399124258614864468775516,32470161148251430589022,1377629194593440915545604265296652741775967,454574999821002989960434274,37192743583977506771558,3783299521304906568672933286503,85080896283817780883480220993607144040,696981374102783361978372380764608531010155,114096771693,19959772940113096557003625862894193,302267467254038449236808307,2476109802223759500190170059383,2505820363166608626787749040760,166172485690399667443894345174160052859,272041074722333990310548094,166172891338591740477302824119185773183,4540129834176254593,23909772878986988360322,32321614270791040504452,696970071039894946381681397786508253991557,302259497323733320948093574,25962752079892577412450068075025031,37191554706249824998025,3763492480676610709047746138762,32026394321216353145484,470287197922664710911758990,459410703171527897864082064,304684728561435151883965075,5709671416650001142840272022768066078206071446,2466254643221563339705142219415,2515763782460643896209788113561,2515764992124405331381382812314,2515784337298990773601278628507,2515783127635229215284381618844,2377133843235266624495679705757,278084522940468074709783198,2218658173032152630233998299807,2466258271770738309985568297632,2515764992124405432539136922273,170161387157173928150219454293667484322,1393962083348219515827363953236592911717027,170161387127454899856350316260863775396,2466254643222374020623417741990,3763492480381408751883483222696,2228553225847157128276899795625,33945143970446965805738,34535439789602838221483,29517817271173190390444,31583672463447323906733,29517817253581004346030,30108185121534821667503,2505894111330611594360492659376,2476107384224474260748643504817,406215605132538870822867634,360275538129070279925764787,442483380261475680100225716,336094070185619924984599221,336094070185633119124132534,319167042423459685991584439,324003335781555780356018872,355439244482743809678217913,423138205676134613663027898,2505817944724565500779637281467,406213243949297436000260796,1257898213499540007081870234301,1257898213499503969488221246142,3723878398533908715125376586431,3763492480381408787059264885440,3783298311641415378067088446145,8600633083084024328786146398638787,35049271596843900279592537636475588,696981374102595161235098419262847787504325,454574852247050402700890823,493256788495342665231176392,493257378863210619048628937,483583611051007752809288394,488421675800973269150012107,4090301396164705704361229619917,4209114615680069486109910995663,113023029968,105503953617,475112864947218479671546579,475123491568991181428036309,484794898125908214825685719,489619974782594029768020697,489630601404366731524510427,282920816586794549789332188,282920816586794547641848541,282920816586794543883752158,282920816586794551936815839,282920816586794546031235808,282920816586794546568106721,282920816586801150348759778,282920816586794544420623075,2317687329479129066854140875492,2317699420803900981371137692389,2515777080644479513137025127142,2456355958758781259940256551655,2317687329479453326032143389416,30255578934535570723561,34682797512225863111402,25680894517037350785773,32470161148247404024559,2505892906980683546669371757296,4169536812676645655879899419377,295012731564541987458781938,19797969280834683930549271726265075,24795342688717003559673,3819512132756706043,2317670402008789161868189242113,26043881732822558899625518589285122,308312981777792936201655043,85080734133505068915752721102109676294,167502525477800362327216208234809529097,302267467019820483630142219,2476109802223759500195002422028,1328619228024931396194343808881832171410189,37635879973039207879439,3733781919438559667073521160976,264782796933714012697236242,11151717557364347468128461730913900002324779796,2466254644403037698934866973462,411048357058066173695496984,696981374102783355927101626065837685740313,17850659869129268600298579256677146,257527913490109977001726748,16950613574683404086865992612748328347095569181,3763492480381300689674970960670,277154422952952319775224271699651990305,279811905220486822755186768686405522216,9813362470711518444406053105688374265420976939,277153449228916991009379161167478526765,31583672470044662272814,10304702164988674459872449950356272,2416745504574418062178744144689,304682365432396758633714482,460609592719251970575700787,10705599157034764189000075640552232148236768057,2476148492572930182322506863418,24989077562165678022353925388538683,2436545287220307378776486646588,2387020430027524740010880668477,279289906678997778231399231,299846662153940440689709888,2218658173474874488003027538753,3921925832277013384419533460291,17039076246625870066642097822864196,36306615475246240863046,275659880251032605258060615,286549955535124646797251401,37783490024808610927435,309522350535433726526886732,305890702469599640033039181,95841588046,33650626648388334129999,37783526057994817868624,26043881727984345999176293940335446,317309547632615659758158690172641915485339541842367323,3050424501049698372588841571165,2268127411667122595333709861726,593522905270037535316515603550956085777247,696981374021624002115110838920198847861612,26043881727981984815934859117728626,1125473186273193690495435806302118689965776031868654454,2228552013379490587304383484791,2416730997464618722024078578552,696981374021574484514277365536343177827271,696981374021574484514277401573938437821384,309522645611320897482625994,380168002392596665094567311982422365111180523290694609,3733781917667456045622029194194,6277856097504861488056068626553275720199156772815936394220,28271817882624286470998787808177093467883165235094506640252386789527884799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 512958320678112718926556153938420043898739422214552648560901660097013270594707131262130944073516286039924793452115906951211182562662054629112206838986575254164950965522121765647669186027110840630917273693223651641843281721514620685397994089176996859665133335802957272619930430655078911214777441632178355998327406747866442351597429983791161881629556232059519317654960282907929215802743348584788963515874335230478553658856552786555386505199182142083958308760162563041944775968208369652607561450637206721953816789149366191166494069754338408797189791149976135500075118199517713152486888804418770253191344135522134407232921318319332080478506913424331801334070409361515583697516025687879304628660762797176277558788583994624956015130043225006603403946679236624953476746925671975935906598426024482460815219023211884006532070118022932939827539376768909850423428755590901901039291789352228007022413987302302565739500562128441543098068628789899422478561379271358997575619043555912774522142189570204445653943116457972943621625553121608033290068984970943351528409895662799764184707375258812644284855775894656152045506703752782519492788859311498679835011804183148093999377255926293116193193360857471733157108930272115818755332298973469053716521635918578206029199856948574500191264260180497606864353328019207691932408358367043566930375640254998830831025262539435427993440613402376743749243933260521591866406187726857298927550180465121150267625145238769108263834220342799255353753274916754309998746849689910870407793321350886244002443332093636280658563695109063243591080793139141490493650255917935554320715231769014038647535837243649074658153520671748464254042413302949030279554730926649271070249192395469814383363842079307323744967243864528680988716510023270835673743585898652809858679418896732335126979998121724806076559569589267927102467599451373882663293540665859484757850031209824072921414674455369918586054354394938261460952040318883604300805606418217398410785679137692270973545542650224241257201898765026236845221724192726391508133481598496729826022103935659628362577977506169292176908038275808001427732574444504029721048719007351683419187625438755019109908377665666822445176946911054179224838482682549313506937819364308720940529946572902168467753874080895017842737896288461600130037364093784651816488713093829621639505339468654980796802804692073277255768075952563586262246202547690612143903079967712079753742093088048703783601140126935482970600933598962744099200479026148474692871507152220578341603833868789637908048918444997419040647662931190349366506242594201104387725386776607280453327173895688935167829605358461815913899629759172072006729089937314631739328533356239927962930416199761390732535463199990938464184233180969337479404410490056098814453175706640642091498671553574218702952647818444613221498537605757830062876450493962230302449078130553392875639978248947251010105791139381794774488472526811401313302596025978416623222125652536765435346320611654524277374492075639377418382894014042274552732540153873417060590505302639959010910805521074221001268062499580350021344866534873273420783877383167267590915569991589880613865106354114642888804787502284207694282516829757566732903533126080689268336597810658496721783005063246125425489625091305915915464772966939199511798936691909131148916554632950675516615535122268079558029319717122346288033783730428066869942818356042428559514952822860419340707623447893803946937748322455475703492921633981165742364319349112479908063471901560172311444960693507797374439706504069945208546164066186005705913921926704409719595628170762820458005534864688817603872743477959829900692899364763840982037733151176636347049681090213396277767422243247341935201318658021732456642058659474443655386514806)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [766339855652296462292444077751116252104259561273136144,5709671415985143864994263313957217326492718097,4107742508908418068,18662045389796671148174191923303445,295011108088942715088802838,2228552016921805903403476980761,85080734133499023252970383310096602139,2218658173031323945910450525212,37045314008291889779742,2238421686427551918456736683039,295012731672674566862410784,32911838036754411623460,295010370201160965587342375,85080409585200949090504828480282989616,1388516896887678726222996641882120607732790,1350403942564537833399225782042702287705156,11151407181958417316454497542933870337952781484,144902403650779691568502618205111719085,36455018197933184128203,20771683409009863266485343301342418,298634195532335740548814115,28272950381411704277085654764596972206051128365059303813750585653546194373,277154422952952319775224271699652515271,696982703574217583366856150860193460917708,25962752021863400093072131648689634,2179001774795568621825156584931,2535588952401153223403442017764,24989077512599129068293971209983461,2476107384224474260751596361190,2347418439799962620914276734440,11240871532845173091170627036256869677922522606,2535592586705766480249178592751,766339855652247421750061604460169202789588998925784563,264782354121764457763804661,1372178030014462924300625890233706544600566,585861495332923009561983511749173471993624746416120978104617539071]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6326960888211439207670250295164242426715285560625003965384953603449165832353637158218125297571754068110875209139146365400037051564927637992926676734502903163030342158338265192223081611023011619221783099031085551860935887385922229389005983276178941894983793226018437249017898016104458512586957996208717178126438865084629846020402292424221046439497704354803760144040400829164229418309757465933729418464059637547981504737321598705458095956329834652179207536119335987359600715689023962953424699856190683589834678581880879461643231838714328487972319102319915409174671171371356972434026405616595422332035747648322461972328379020915212108932268001104076045349292415682908714078383424912273349359596534072074182635064230778870405859651400896503430226449459558830908229674903735985203249301416197902806142881154255443670060159687771625731030593018143002732035540921329156139944813762776965461779081519997375310112261084040361304523605967321669911025702579702060228702907291240429873253454472891357059025122409970641255343573691766912990809616523485102868624545635329210861434916402318437126792961397218291622358810288619980978314864354503434478353211583713749796441149321622096507599391989762314215648685589738412420698874724160959332846948845539509940938921567581507238938390488542158291081152888817531631402160675391636684198819270123876051726711749097182164123797413665164695975590805940828670353178726870763688294641929236077491010511822839752970070309006608085637750215016087516528539508852498597379657811964646641510187523146846597694815889807477924585854018490091248219228095322234123280776070833727936912885398814725386000248152189546167246555859649066634515178777661614394051497088434710652005080862176400638695659818739870721606301038283739679916919299763181391316869421033180406379978629568523673529191569943727748025747056775054241945438898114312696047619226548922425650719041883859467366526858884819154505556741705553233128456464124339548862131914828366870698037760242424048772864008166666238718101026210249818087035697144598949397332327607210573311969827213573803171944421811549124021369310605615829845323761708070615068116418991098995582442239468792401210699687087627925209359376710831056909527837350109716798191953031276648930917121693418304339943036717811573693921490835136734151762671216660631800642478098328004574166371376530895936835461448806913254679072948283987863605292110995448335612331171869565587302310811763949992510887407683737599808350110291590845739082101721704524235329250864114741355246821119553102647094947461029729769111909925530534871905331310100340055905555638731857155490873283945816430131219943038497057875936718323508872223835401378424086217825821304905571317434215728113898032145372358743422989502259600612487810360632647915967664596972229426995192940058531788405883909795813655904293115979033062149841047763682573081378914140994557872072953940716189442430182873191120108505772423715277105974229861147034598144965027861174667987332378020597)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [295010370201167567220512327,25962752060549764262578405214033483,3451287888354842043428041467610425351514775663223345208187168713086540,2228552017806835285577062618701,680641837260320210849177688211651086849616,1862087914484796323682153469521,290166990302589734903617106,31879811277092125316692,10142403264407387126731452154549845,2476152119645536931389383808598,85080734133492979066594167933251491425,264782796933714012697171555,85080734113695610434880810926969329254,259947093583189105867265640,2436561009897618968197820126826,276876482852898333780481643,461828554846816746537981549,1393965405119936693077053500644861850949232,29856974740725743986936139279144561,35421784130496021436019,691536856231969060364920366684918390986358,34093618750726335108731,305895130084535885419648637,4143813095423579774,3763492480676610735434146158207,3050356800613450082206221506176,3050424501049698372593137063554,3050424501049698372587767830149,18243686561005654557808087485114705637470836362,1065681701128784267321395332142932783121537472054204049,388084079850297963568535186,28042366043833304848020,309521759915285021760067222,20528116214689959416857079166801560,2278081712621087464774601807513,2466267943767591037377671599771,222466703393909317098968733,2416716488878863553430177355423,34241282748907394602657,2535609513438380730910772795042,35273309543754053523107,274454203490631046095017637,3763492480676610709049088317094,309522350535433719815771815,3723877189608053051911195858601,2227012519653604516969650643044061765899946,10142413177601617588666006243120814,299849025120701881922098863,295009779797257610433042097,19797493857452180447155474391045813,85080896432393560500852723380489983670,3763491271455481086042254513849,37634781048553328580282,3050435381382074904257051629243,369472147035838,309522350535497504375314111,170161711735163211439886776132865103554,4199247365354344507983027771075,305895129976429699126924996,1663987281658921707677504771782,309522350373323924439930569,44214974365898902536844484252674918008472383723211,2387032521352242679496432883405,2416735833167915194939288622798,20528215254729396253992505972135631,2535609513438380717724418381520,93547479525076172403208081895146747496822882965204,2476167837747515529981718927061,3050406367162404153156858975958,3050387024349290319090063021783,2535609512847994848568916416216,170161873994442462489674380258166642395,203121970107112593835693789,308312390563162490262492896,34536394557122156009185,36306507388855183972067,1393962083753946968700219442862179407369957,2476167837747515523384649160422,297428369414349415783274216,309521760131563365848553193,166173459731331928607828339608989144812,2436557382677474330519436203757,28558890586300848794977315641628398,2466271568626570575564973414127,302264220284781517201020656,18662085000253069805333309088339697,20609434034498828371725298236135155,25962742176372263129407868882032373,34979170576848733148918,20284737157021664447071434536982263,2003805897119490486601946643012169627080442,272040631477986096472168190,37488107906052837644039,25680714304861597832969,35049241881443712377145271124760330,305893063778893483495560972,2515783127635283258479910065933,2228552016921805903403476588303,17687925161664587275744380991051537,74445774203715786664649797383481399059,291385954159734693022897940,3723878398533872664338930374422,2505882025615091074130676815640,247858867972308196580267802,696978715159736605054662801764389818603295,2069166696128345225447508863867476994955040,307104349142302925967628065,2525695103493445145635467237154,33832128924828120125821589575046947,1355847134777367443422545482879348780570404,19797899940475415060339222150616873,2317695794468569520117130729261,2476177510334736138526879455022,24339961177119318538453712347698991,3723878398533818590357076350769,3723878398533872664346716018483,276871759909884336914143029,2268133457181772487996588857142,15165791793430176882029529517750080960671160123,308303831273901288814712638,36602663981589582616384,213351479155282402505389974711704524613,84416120135610193865369177693877606215,247857539806734889492551497,2525624985795889471744608474954,27585225980556892053241351174395723,35422018535405181605709,30698553024673011177295,3050406367162404153155515979600,2297888753102746234897924626257,694496088246321815563673672478376517048429933019535191,308303831273912289031690073,766340949726834124133332560487554871889338395243321339,290177469963011560450562044,11374741344231438828844344842158549602468337662,2525624985795889471746756155391]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 586375009064664532518552678611694499964915150001771542471658709541646230312120334433724866048889534322161198788278446126276359173335766129371377043139791345049863445927759091795932858784493766120669283530900996877875108395979106498866661652936129319325846226907946909133097469548449529802509768420085072304807572430543587677871860476011025639593323967689366713141855570154164820919309661110525158858640797479455057433865697361102130601591124234782504007934568662188600875972954154000355720447120013445249697761636846374619445575600237744116546949511436953451506680442141130035927988737672022377710986985738713009053222377289502512577099843123389329573139737938160095387908312019486030134444297601614955197152692862057880532520508108226000231908383199358344444513743015183355096629049959148508530006825753556231804372884821284707379174501717047787017514234849333003439254664927332650884190768750265820175167514041474107987105917951605871249154627827642730471086893878666806885805525088762801202780830136768578316770438521130460049716521916407355155782642930589254696771481585276863007922340571780646368850639848424975439887272109378314844713598525680711467474928002993454156267565969625771616201892028299829458959519608572033879361362310810821029988471251371015352171962816696387981366397690861225530070138965474982052233583535885115635693531213799343716175335504689212176786206955527861870576248933381248862522459692771369762535271709148290703592135865439501487190344329824410037367355459256234586470205036250772845293546375424633691122212820131274833195421011687027255610103442690968650443085842754124033776961664024575566942932151777477686691491731284312891765124539300401056445816834544377487578962631038002710894247096277492377608850448860747909321042849967395845507233802353562522326665464138494189266830248733398761705943621679284437016261634570504271988422105179076220699519189795923127645094585579523761676198395956313719301454074920051343743597231575409383857860203685984967243407124345990907632339302096147888394559792393219640439521584097080905907693752160706689604236959256105031408995985922456401121739968202498164389671444740493101953547231648915450485180469199694513925472774856717600089791555116074684882185314143805868181775611628254848816878227307995861163709213615364006494951902731703431841665189159281132814974763335527100145421544765670898018260471865815829276432020567629606163881182794064538065556394369808143577358578582217947362044630378838680017449550391442737264258222354132769765479429827338161133818277783082684663020982237141030815241133755049316699418062007657317291496191805923403487500016002575200489017108527867977308495385659902980230576780096424619834546050105433643053359043942731993834179848179553049962228014170643948249072648699712440772492823699903273742705575033115531473719082931403815929083397899380594913035193206190541851563074192341510669243868668719211137105097083104987308546438509363671687359488580986522850232277150243341202246829079897889073840993596295531534204252483736913355543170780475092244299473016812965896621149805461480744171805069696535607442542804336539935019550166466568864219049702683718712113396134906625116335176713816726470664673806071519814738679277515122870406451465815062882134892810142060425280199544934046192071097697651645273580569475523871634211538497372054779076968341047829)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [33945143977044304173211,93547479525038949800515576003738617548009565853904,1393966070950601830540751618602072458664213,11419370021325858296950646646027262406581033304,37488324131611509561696,37634727005357800135011,37783417958408547637606,37340443892473248225639,309522349994931395518699880,1663987280330666062377869646185,19960278086147424687330798748309866,459410555597586292834474347,272041074776381591135361388,372357417537512892522469741,257532193801309606060923247,309522645611327484350404976,309522645521233511772428657,459410555597559907776633202,454574999820965605759785331,411053227052551430178740598,1238086335987229865071686883703,170161387157184803612259233734809885048,20771713134082639362441843951475065,162181069680248262223097674804340463994,2268167311384726566704895465851,1393956765868269497014168944010554693130621,10304553583165017636569135665092990,33832327020622881016240913838643583,10385792185693475230774514389129600,421299791058940679129399593212833211585539406570826159104885791105,10385831800987052239343518724790658,83086161774936595842370646887915395459,169496691514600756586147933799960254853,84416120006802767036113277992681085318,85080409288071160260177547784528468359,1851292943533957138919620284289196445309320,3179183572322485750752964516233,691534197289090749127813928426111381805451,305886274800611404637084044,6866412216730419910959883594036433905282833476157209450896,2268132247370401045054315665809,696982703573979861394791368157268372232600,2505877188731220994898714171802,2228535088418015971499210840476,138255939153299035482877715916137830813,2387032521352242677289356564894,309522350283243140362934687,2535602256193645803446979041696,2535607095586705494857716996513,308312981777799533271423394,1274166735317814692673022323490898125789607,272040189134397693611645352,2535592584787124932802786138537,10304702164991035156725125017770410,309521759915322405422930347,19797890041790804217986280237177262,2476177510334213595615309437359,34536502762275232356784,155537363630074483623923312809081051571,31288920899224704031159,281711742544706784499866040,2079958107843817305324286220730,37783489987422799665597,2505873560772323853564369967551,308308849382854663074552256,309522645611292308568742337,309522350535486500937537987,3763492480381246611295070230980,3763488851832612105955277445573,28337441763843861027271,10304702164988674333771660383984072,2505885649293406934004113480137,165508034357877941549331317120837097930,1165259762553315648692259607590670926354892,17201464286141474253042658635291085,25962752096817538851017276697385422,309522645737434879845341647,696978715322273227605948756215245447371217,2047287610133040995634280564431437151082964,299841940706286436114242006,1852161422218433069928047450583,2079965362136947029619396680152,37487243104964090763743,163512407106055497606972960848680131040,291385954105731089848113635,2535609513438380717723344640484,2535592584787088904016773519845,170161387157173929478655243578397432295,5709682301697571530745411503067556399972751849,85080734143406172115689785660422920684,85080896432393562271902303833058974191,1274166735155585137285527123814519420492272,1862087914484796323682153568753,225993748123297664182642430146966755826,2505817944576991548189960870387,2436547711122496689609221282292,301050276284162521898818037,279811905220486822755186775288039217655,696982703574088823093889658419789171923450,2525699947904541684425098729979,6032620893468080045755205312399306941917209204108198943231]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 14032788067006405658381561015973213240296985844115455304541157258800750612942372461699813594192095184644599903390303818474556309294570781530300122173394215205570131329674420565276120607214565614247908352729209385872630695336699126939116134686509293121107214770911694015485849030352256080653224653160657711459696906216866002267851959561117183562615606521861767822171206430679333720959751061731424116731985734053301022309994145686040931530436579527172860564602495106458138776708523625471247643549025197165189341884993542270103336413152924893128427700927439945189970453823431277361501474723882454411761487370629680247887274331668292186672414702369207673084304941711741388354396881241612975360531684002521914262395888838324345160510418168002391130935917149013873949713683704225817805373946387551087813582934355942530219754815686967694193335974967510867833190547217511250546368925236635919060285671890466371033991241466067043105873010634971919914390986552150925440895467200302422747122368940191609992687446530221992058305903145877422552065113383737034563220572263270537678206676981578953208797043158264129504869989456501229613805385780895788252133542736130395104692242423180251171220483573167588441526947729161920630475381844432063542758842535881904108295528183251888983585198414680460937701704120744455625458345930242145541548195109104254654029266139478036798425743017009872280346772796947469649203758476896910114818299657698647140991302736538382379766491274213888272698796223924007046404281887867786505652563970095377579207373409057237364627433129108847296714548714207676281894200197550702911424269307533231422039476219193868553107642041496644988905474729834004436380493346079375478673761624669984003989033465907705717528973437041196530777528262818223377175299001456444948091462365895106869253697300281391227081795430353516314715707551006260639767314950628766754097508478425892618295948281701870242794061328952303076393753467384915260388306020018828730624742089567433240766834004439754894625353913192708395665550827329275959194836941625469764984756146908052937627721032469589470993964782604568541818372835951707225198807469581710855767877033036563017002357487824214152352166731232179555686373215089240101119847971803770586896234988791207740234234720205206335021712120443244091745474149514997399590040066288448935844778483287458806533660459279617663894057287133886372788128013892559511868297097822076720221431139912074803528697531634327716872072959924968028328099742339813063178901263572192103757126899274829722433045053744843876243986440581608059710939058102209664092198847020565480115756365744796523635284854124017995625624046306380517279029357366314057392360720598732595011398018404343090027890101696928968771352335209904711936725481506289379846504975817263564447545426558778297522080679229584703439214540678558100271146308887158062098306203511669675430259579257289465965820772207805051386305098022840010744731346345455964537343989393397534058203144554210122222988291680272886054281426638878938813970923741526838802278395635422031973492659481340305862892825555730550389080205156677983431938587314843536041658093296161023640285012756533267139368182311672167865989341381748437841552269513276901299973026596811155063487187393731244463939269816636308411479131176386972329)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2079960525695456534581293455873,309521760167611957567560195,305895130102515090966092295,4278471909355921905637561997833,309522350535444721643166218,2535607095438789152135241964044,257528946796050270118648334,1257898213499792219662293146128,309522350427345129734838802,28558900526089675518206931089725975,2387020430027470696815352224280,51428050040172485195369279862255937952424446957100432388004378,461828554846766162560096796,309521759915375181712628254,2535607095586795531653274835487,3723878398533872686337485445667,309522645737417289002293796,295010370147117773816502824,9219996070721983798225603072662782355120187185826428492329,2436495720228649482054496197170,914746799889189085788320324952079732972083,3892286588954501474704605452852,3852672507697369305907833477685,3971514751468765812298149403190,4011128832725897981094921378359,4040839403409636916887861598776,3921997159638240410497545673273,3892286598695391283899966691898,4050742913983030149891693353531,3931900670211633643501377428028,32129000735384866431295449568909885,4119665323395141866926994967670210981923143610673255356990,502896506573474346670940203944431533044548187401165376,18243686595566799392792119281109381603924318785,914749458669699214114196137807873013062210,914749459643373729428114477731924622383687,28558900526089675608294316799990347,7493741914255329007830958923515170754182453839,2525699939344351599937371052624,28558900526089675608296524681812562,7493709241166497477164406695743588637710948947,2139382853850607218198875576918,5709649635920062369688077963029934654043494999,2466273990020326920764349258328,4040782583748739252703300098651,32210130306090624194549959415241309,162184315222353895374032518914072779358,11419364609377968146825804879265884638016707167,25962752060549764262578406019603042,696981374021653717518250292483452143016549,1274166735155585137285379549861929744079468,30830530399284500387288126004828783,10304702135968403554446448228342386,301050276284162521898293876,4107749086650342006,2047307549526969234807441359943370072660611,1393958760278249887178221021078019966638730,3783299521305122723869572930188,696982703574217560394166525173456816282267,502895776268746819076542077066179230188908804988672675,3763492480381156550302202993319,33748837860482896358188916876279030563435303153070324069636785,502896873064084296795560364007159652676395892986550973,2436554964677522463775326411455,2228552017807249618943146269376,20771653640420482012730639804275393,2535592584787088897419703753410,37635303532075701672645,921953237446683983492639817489986156980167635290495686,232140323704228159727868615,299841940490078469628369608,2535609508272229435203701119689,272037974534283957713115850,305890112173789270858406603,20771653705709708188312407660305100,142243623358559039147004346629717498573,301054999191141112865397454,1257880076069948437562737531599,3169280050826692272139925953232,3169263123504034425896656476881,10142205125085246017967721440156370,10385851615280202633383372511419091,10304702149267915897954249730955988,10304702158946406058651975116921557,10142413171556249846133802480868054,20203696703488673520364641367890647,10348798159454033238424890366961932174093458138,736403917659438176521336197250978241394789821671807707,1125538955943208975303224281994992502348034689881807580,170161387127454899856350338260223138525,2466261898843615275038140537567,754365772826825577405835192229074616585336927543925488,10304702135972683325216325318253300,1393962083348219529120825458379667855907575,155536227834943719758981676160710351610,2466273982050450731412783045371,308312391463996776758844156,19797979183146072394007623774640893,110348280337824833009084591246181799307020939500289,5709671415985387303434368606771769558005455621,155536227834967902260213001824129784584,309522350535431527503633161,309522350427358332196887307,696982703249649508479343382827343434717966,217632033277260507711707919,86239034614556544972368269259655990789195521334040,3723878398533872721526152502042,286547594045645037872880411,2268133457181772487997931035420,276875449258699078823484189,276870726603950640061487903,309521760131525973862292257,30911660040108546434440618560199458,151546921076557315087465407751392008996,15416493386689754300513593473178407,290170533932934933614172988,81756933848534357692519516704634182464,1361253765349846611563246232824082445572929,20203617475326897377956381836188492,1355836497058732809791618790423103184018255,36602664190497867602770,1881894954818214494106166958932,11419027014041464830151101849801763829335726934,2416730996874286876269943757655,29856974723800339592255804840254296,221259253295808386007866202,309522645683363088960822108,28041933645486076697438,308304126439840662987021151,270830672514492581113633633,20447154954256502023191889649474403,2297888753102746234881818401636,3819448341754452838,1897311298961018587435409313373853880085388686646348622043750223809530147223378793,309522350427382513131166570,304677643984518454491650924,307104349844871049873988462,18422615200298553850285640030299149463544994671,309522350373271147880815473,11374741344233143026665970424520516869722545012,84416119897888222538150001747999333239,170161711140884292589612038336642554747,8475197962124370251947439175031292228221016956,1897367392380256419531398378901182372648226664173915834264911271278414704229489542,1366698948159147594323519835218353235172245,168167626293144642125350187736642231190,276877220794718876200475543,259947093565170309311273884,11419370018667321136125901184892679427158449053,1388476354703521680177097342096710674160546,2268132248108378920784986479529,2476164204180808097877741509546,763338295861915628152366391025521487790494710702021553,309522645521136743473454002,308310325320554328553397172,421300393440090777551531151251320477096303417967010911364746320861,421300393121331705051426268712784295449039107774313173950557068277,28162535939584051340512564662393271260738969166065641902646920219181456383]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 145678607517102474425056535753412577954371459330192345141898915562914372428165996707982810013683676828074297278033045448951677109132566352919658756021214627912100091115081941580383091053146255131517725323402143158540771928556933801200036260261488532051008983932827744705755031861299683537612609623745353305977793404633870021333653927486042621440139846601263324063963378040827404313359139984099008130976182117956475659205729036594603351408342676919564485348793030646940095696892258728157985355042956442421060009462278680360224901655668279409612286455137648412322570305700531085452725725215297832906269784861384870404514763491214660556315806342289854974593010065405077201770068533292160676804668772743043505998102073587312947263753071424889874980576350750506974994431466318227246821723843356255652919324478931362203847914929874136505098163261629259375077652892874616285971712341117653955463558725871254224198677768800938475898551892377677296339444426816161311975112372621824468373646033497779885072273576287034091694767348810336853686516750602703691980286527969029935950066008642218451469935547064245353717257814894454143338356144894595768663077461780913597656902040528818578225466685342479127517018945388472314598827090536467000110092660231716330510899282664694750743991482237695676006540286231460192594850414907084115132104463576810559342000171430025293566584000808111877463254751274497250016223395493735854819946900814206110854909578636210188874383493701782805920056693030398165008646828918593629731127111652068275739794763874481719311702074078434789511122025606932921216052183506511876261394508725094999668470316670820037265329316257711077158958305482158055513540318621859737160080138947709482516617282702155753110064193479075172864034004488552562511102689381028790228490289374591439073772569600281873549474779325474117560120277569807510748532071962309220510036462277980492808432017702873291649381923399393600508949728841728023176582847270192181721725361064662235804773402166572118531178264405669435064295578782510005176812161035797391152008686771542170204314167399180691214650062423932835957204447178300397071615360264725281393530012749954403029376502091319098863877521441587671602412845881930991170087388048348335586338098140422327122292578124093355580389434421668213411376376797154639499648138609229916801143118901204256022136093787106576319919200262766730651805071253463825860052101012602103041232729733761291584924092411290724135229026354875737122744556530337610834773362765277739495086804048787883964874836315957583880570166515041202358512211298446464524286332843923373668973891209698253670961068229330861047870799010305395299038486281588108598100513516434887087926462748269678450634670429328686726318315503666851829547167841377029013548482916510939169312151049157843623511863182505750004971603076920936749532439316307489719720401151373804862816870003525119330977615295305332420488958651367779524165509424565009685506975781790778610633805331482738118137048008184406752471792168142249666501388490046205841320620125971480669436736412605855239834881997228537392564659127382482101716542519106884948253092066139360672689889555285778291134249887788021665476309868577686847545025404958272313245931051585030567314764663435086603280613698711764154890307320197983968167000804772709604081300974388119964523259190095053646657968977455804431253420475540035913080355903414406642905595521499142960729581218029191944103631028216892545905424789516355094413018691108017201358861337687478840015652822881518582194794555461032877268009153199804494909130869602200880995657400139954316944696544106699166998037026794667772962)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [766340949726834124133332590202952551214797176748383472,2268132248108324870989435477233,1388476354703521680177097540296880283720948,32026880723170248695035,421299389520735725034160823542975135078915551624366377463924923645,163512407106055497607063043837954628867,1393966071031731468955210636251286054640909,2476177509301538271429877996815,309522645521136743473454353,33832327020621847998572786104048915,19797890041791246993900453969009946,19960278077684647973476277436030235,279289906697023172663287075,18256278320419099347183525222587685,3723878399419406447471489752363,2535607095438789152135241964844,2228539928253491229706305445166,1862087915222720129826064080176,1862087914484796308288990780721,309522645665370679878851890,37783526022810445782324,2079960526138520670322465283381,83086648750900355681845256570205642042,2505867516734332337680407633211,742392420663269828983902683727121278450494194438118717,170161386592614027705440274710934068542,37783417923224175549760,30992789678531565876365894257450305,691536856232048340511687632346929394359618,10304662507381364878620179015966021,84415795567535306352132763886609210695,2505817945167323387346222488904,137757279540889691803220888449577798779914090847585,20771693316163154681712055216020835,1881894955851250196423620631908,1312278360413147986811328336872159623519592,2505874764828491296101365161322,658865096222845454934085231954108244073836,28272141500726619175604124566523043513905648955027524767156641491483630967,1388520222959445007648643558375849421184389,308310915688428879440485766,1377615233155700474471711290419100461047180,33832327020622881016240913838120333,34156647478486546852604745595624846,30830530401702795198710924717497744,308303831273912289031167377,25962682755250377431154673724071314,212686865038518680231740483573186862483,1393966066731850725833964764488382064893332,25962722369331634563323470496046485,309522350517454505678577046,304684285785520988619185559,275659882268902548737269144,217631442927400348351372697,34535439787401395215770,232139881090491989481659803,30107680711777067638172,166172891338591740477302824116497587614,470296936974776526600019365,484804046810152076696493478,489639750088610593395318183,494475453367069110094142888,479968343531693559997668777,61388733712582317708855005364310489873602073664938,2227012523872900316502944248182297559080363,11151728446399926490721623331694037678528306611,3931900672130203148748774350260,151546921036939606610116493107076177334,86239034614556544972368269259655918724972201385399,2495990595001978371716375027129,1355836497058732809791618790414306818563514,15416493386689754300491601089568187,217631442927400352914775484,126291913823766094597598023181674126781,10973240797101630572086985925539460442811178430,11107110611811696852248333076588141607359258047,436447014025566909708246464,2525695109101831875173613772226,1125538955943208975303062141538645805332286817480515019,1023693657364305369995446486156046331289042,2466273990020272877568820813267,2416716485631840332474699521493,13630888574881387629948059094621656,13630789516704225927292148277976537,111663752279013594183406598375925226970,111663752279013596839953944164252065243,493266528664461552213302748,473923715550627485418003933,479968344648700631291534814,470296938091783597893885407,493266528736527943417994720,478759418901152393321520609,475132641442308505797402082,3921997160081160453030136782307,61387797048615543051446435951649986379897501195749,13630829135621776633729820454428134,111664969342447779731961811060960959976,13630829150130953333196330930281961,137388647656470295760417030341101967759536422002155,13738173804382741205284590113487606550021053933,111665456209411159274407334344532434415,7493731025885743187018365816268010958565416433,4040839405623516472290869255666,16771837412464752425301436811286670034275704308,111664239264854285348659116995899563509,231605383173952464286548988448956772471360923662884353274906463061111695744502,61388778450205602554492560649246440999398040116728,110350867267834640000252519356650060291016248204793,117293000143170379499113214470533063166532932214267,2416734624242149630103517404669,34535439787402737393150,210377886208024209373011455]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 98763678284391736378753747438583237729462746082527921691223591676767949257080761926267885137091742458839422690664398301229071637269265029152663923204960570726383717712735285939708173585321912940624830011962806521665916143244801150102649484634588302866679833329550547254486486460880361004232204242483903414759345983041223925106609813411389813870963981460880076856990457967679139773566974253948142106119413167167786838669394909429928201986544997310842633952828370298959713596583922742082694981080811906700783097793135169236073677613215873334314998696299861767330314005400874769115748353826075186247953864051627944720424757262509479473591494532572127625548383924921422866133786564258687252960264708414953407470461921587959219100136730678076071182287265667524520684781664661511836775389472606855795539492923869043481901371695512055938444454447716526917539728654626941738964438802066499355822553155898526989499750832886311780076460350531663126135858630866844341481261746725594156733438509170636160320398446178502417333163456107336250129936684860475266161047888272231539894286976301488430433796572001604283537428906403341719516388197346721413935592685092630804521615245667056251144118977850254821187135038453801017431981078859182875775982908187844927790278889807325317713199266005514991512093650933940137984092178481183571182492129826499604781611095602483758305428662414407662315401438540194948066865682344311619850928106893882322552012606702341295712462730972354193952907313852178093865195029272104349632471369596916006466555081363849322276518836951428973273513227259724906634950439404221160041650535235155606213121199388315144205427755328010286239202127932527929920836678992374556178619594189535077214726465762943014405470470609932912117751869874795106846128611542097898294123720994195702535694045305092597403863178980965226954432010467520259643333743579153037092759810253414811269630499283820884309583652376623554073029975847171913172328099798665800130534689795102847882460805821129411969720025509306180232580441623027652991664601532687422308901180455090744580057010813364146932747495292440602116605848088711093268748964352759314097120197746570836315526602842236777305727350036819779864420738095124892590713728847808328469976528296265072854521655352552659538552147285668457616443696823819065840359850138016817148277599891055959158094409332123546225173051121386307540639846524876762206508932147749897671689659705722009018820874813614516696528221013800333909310727473573301887022990762222714436781292647199542361054603222281811528130717386870056057836566915552126262013615393887119822178446494306764147174307390534838232357287582294641794752899529047325434100391279561149715390967661109167336913792886726961489640509423275163909449108703089865820701001480513083283311416516096493172807404584746579065507882998289920518308559899002393887223623340923593838716139697149784501294748329918880070308928049734372887770658989272966936000798360660616839652932378733333262388778851619574952597182417188831910386076799806820467054553097123453336484598495318810842527375483985775453572843285932251986666072656046675417559808541961141902462156226268979897580109833117299018253603467879806803246486669132421150716233308312741836463937821436153915294460287210664186614960475459119236682181764509747354309774964351399084687717504126792)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [232139438260286119052844544,30830530399284500837718460707806734,287758586387105632583097973,93544669299027679888627549005105296384815319490168,46773628239750298542033005067642304356063705538170,13382069657230765027853973417681252508894633595,162184314865784846490311425783475117697,588077058089850239291902336112453557034628,1257883702847407281449993215626,245252951054120384636087392799660187276,380875690648611025629514547004704094967160378877718262751496015156421522661005,137388647656470295760506162023930515139329158946450,3451189148037917379835219059006966374763902716084272648663290436919115,2347385801311392010981060583244,3050356800613450082207563685710,2099763938070932324591596904271,7493747365421205495453963293044206368205872984,25962752021863400093065534578925401,309522350427393520863944538,2535592586705766480248910159707,2535602258554919147658795327325,1393962083348110577100217526986461997703009,2436488466673677744487923392362,1393962083347734205850836439523244337536885,2139382857244862179753859850102,24339961177118580614623372737945463,1393964742047649535426511072562704911966074,33945864616756353703806,2466261898843615275029819039615,2387027691404276312182170591104,37783489987423336537985,2476177508120604313369112059778,309522350283216747520434051,287759176754973586400714628,276876482852898336198139781,301058836402119036642303878,284125610047548079493062535,1257893372483076767402978746248,3486192698523052831414101712777,165507384894863635724244380632185479050,10304662541237634246401288803164045,3451189148037917379834487862124394960193560663452703912857346201886606,1355836497058732809791618790414302255161231,502896507599455649055453876620739255039610147170099090,1260179791962932002343100627015932626963373623253704599,301058836456188620181381016,19473371479665468778606130571255708,18733306608603552102379056019385526891674476445,680641837828663489052670360903226650927006,301055737060904061247463327,7405521343759166479275872531124049103781579035468706586528,1388477019642087655985175864137176292007841,1274163413383838272445665801495345559248804,13630888582135385269493603172097957,16994082604698738451984910333466970234805002187,111664158075770565911839551836112691148,1125487801601804664199538022491584711793341723543510990,2337507671391592660293560704976,3783299521305122719464814518226,305895129976396709213675475,305895129976414305964138452,212686865157380271538707378892490710997,218840368692960791444594647,33945864616756353703898,203120789515474282090864603,4314012754481899964483127991054747889588775724081022438511711349645277,276870726603950640061489119,305892030851352330064142304,36750364191111018455010,36454369571818324631524,1393965407391289237470340377013635853328357,2446396823281625134151064526822,282920816586794547373416424,305893801954967172131594219,442483380261466877296320492,2327553368222955485343113289709,231605383173952464286548988448956772471360923662884353274906427003726569152494,231605383173952464286548988448956772471359594110340290840741935657854429863934,309521760077504773130821631]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 186821987152456862717958692219220002294003652183052943984619997309033767896241360996964821221496045138357240788918780517125514608620999105618673227708720119885192539915667268166638485267111731037362930231311771148267554377329264130719512169370856148070842601756759644178048600644851861312573287026330816452905232865226511940850662416151173213497283535710883572745264855514472916208244322393594963106758508125287469451401792943669296440063286528526972614695506777701240013948021771066102294363495004787962448547557402620680495628415384938895988488107648999214727896534251492791892514602662653546953345114228243048266730816931462908527055944347286822956853404635381954423211693103640615813114948950977977842135316719007029254867782785283193211035406217627836118238466705700779068339025266432628814358204176701938089964718234542903732520343160257586440414446290421608780238945894390911673442641071257961961689746620394417940208201427570852098387872016082161297237375120879218865179426976765593599331628737666645107630450820811038637013416212630713648503162096976268674341645867471976290517310861514712145837281480699470476302513370015554457859633994197356036971814328674071915815471905578939257954536356879749458902880460795516253528857988272876491531560820549341024629037504154812128266450814357168140362069000609172039193622950225016105564916436608469736621791650961466441627382635787236158279081891549514276449277137782553463369186650744128613177177945244925130946593523537881677661954587598869301967057115310997641951340133923585260616891200928777077583387852148792588572228778589897106882793116501409564443404958158458193295698975679190290237654546458786383696366350409672285977333973327694033410955988076461031330769821253967868967841979803122763519751449289396521866576650198202633131160638586248819299424743191556019343157534380723680939256611148267748083493475372864135381926766642508506862479324124930112033083040994783397983684225935122404608974356762739394016986181557829681029238171592274777379272668982146363890465288342980827334874862503989997690253898739511693994542999461765560519025253396696224974698814301130176023948123165846490849147628449761451765776132212957104803209872630394347578454889055607644962105744215808754835420063483073824222752276553709205172459143781021433857915165988132964023109903393580229001156946979164448463865803753662587791701770984483058966308595007682462388181028733985356642348364200040431429196098736335397267695427581060994657586798001152195182391421028256583144755225653033330619596481517682232395722424287370546669706103676453869888272799693975706920362325573815267371778324032755137737260948607512363452008296281949753232256168376197967294596460802790189397788948120709685035423020728486008178402247963325286611423420411834980765678780864620506571162628908755961393238635252569275294856530919638566852659093853360071383085931035649631959944360692959417977266072182626199637844540851934050755684085834652588031036899906659004180739918218216790037748534503850952035252045342121099561760811851252032895014918906233373689429627480084107737767843240037910093670203053248758296139794358171415409284351805)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [34536232493505190305792,2080055731869835063316160683557780145872939,6277859087005211784908798614483384537942571141058029428809,1393966071031731468955210636251286054641745,305892768648958714129424487,301058098604442265301819496,305893211515041625350086761,2317690958323325808568800911466,84416120086082913803342902408424956012,28272141500726619175604124566523043514570425251816933080745595092247781485,309522645683363088961085550,5709682305021128614982271691762444252172263537,170161711735163217490725077084796100726,2505873561068372577628196184184,162184396035040969574486173396979949692,301056475002731203686310014,470648051692188193651483899917719071208779025425471160500934484098,7871399994760269260824600548079128756849839707895677034640,686209149240797412875270644137080966637533343567782734710625411225,272037975092747905303879845,46493614581129275589540349976160167842670944726841593507262470355294625961,20203726411631174452468219689312428,301056917940763953852588206,170161387176995478250344712985709387952,170161711725256067742652086168298201272,37192095212952838643904,1393962083753946955408824675698272642539713,10750244246118282125810377986682897910501482704,291386101679666075253612754,309522645683349901532930259,282921849910707452722290903,2317695794026532282062182031576,20771653709336484908462598176121049,301056475146855187855188186,170161873994417072833907209801005539548,19148892559436278196847410905620703,278086146560290300984828128,2367227903445868810935809089761,3050424504739119251528302043370,585859886702704322476261047658499897247055209787545281289981010158,1245112348821723974913603737088087924276617952210728839042107048216163624411963650,2327553369994023124183250968836,20528284579370858365524940661465355,203123447504174285474504972,7871399994760269260824600548079115458222993978625413325069,1393966072005287129930490870665942830162190,1393962083591657975272223380766715958010129,10437973894395851548577904697377637932608004371,152877447324839575794104335670533431572,76534544089016360197299648074087735153081327482189215857647897,76333676833485448137501685701662079710787820131040857995223329,2416734624242149627904492609827,162184477570773288781391454091856847141,2109668667310980931622802825510,1393962078966694111335746549717140463952190,7493747368079661487023795038851820488229691713,696981374021653712682104292167166415249731,152214861795708999778240702730497958212,2270475617633979135543969536739852451357010,18580549281233080221712041704169814,766338759660052607719649205577976496295450103757676900,93547434923587769346561416137597537370630778003815,93547211872565017294539511702687485990443565719942,20771653705711036353817545027101067,20771653702081897045164281646293400,51428123599956254282402251340333491037961588512734978791186877,51428123599956254282402251340333491037960555296677570010161611,84416120086082913803378940003683934669,51428123599956254282402251340333491037960555296662175504671226,1897362868478990729902762591739077138896938571949287319284447710828339473700332031]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 253858982335006028244482969635585316675288853154215535344614664053901085567467806855622389437307051958742879580493286128039246155913181748298384166123880539118854906274217679675456163895839182255087014668163444980909569290131984905073359685212286762054132181707894608767478877762175045981020739266481924079735201396962809459902770611618479304818070746521560221569297416300564245858634081673857288203022265444529874981409287025589322547285466473480066291329374786742495601753947556409301923195809811930763207294700502945648683387143354466306091667392350584510124182851201600176906151415344155592903293994001539722422455257043405378065998456845222135578954566724045607303727608222932487204846014262191076676958260468674264229252499659633455353346617319320753190325853103142283452930115142634886149975858688957620440665489784359969048433273860427217509478628893447167876902601310790316723924401225528532539553806118647994274662883691278599191613053786445577158909482356913645911995895008533385073977383588514367316504496078083684653209296082047712895116507800697214202260363311118939678945816914539780936490185966052207938666138637467255359577688162190683434895606506544501396455790308219845369011247266886526870102842806089481820436520227177845177889946219047537064570299103587549467167751386578907455217238731328071872936722517210781868171899038740048602490492260235421541405385232103271064770075246419361997232751217038751477638067877474044102912599581897247662545942302754838120379777829450548133468427747832195859906036942161897222619241198941593240251422427519938765130726486034995532615043786086291972652553740033815063376064444714803643191640324291290119830671048640891567253516626994594310070195016817222613913764921705796316294191150549916123976594662676547145774170169552566445236423492425407590326526606450669246169014594955279896905227339312284997527367211468205384371354179226401942726011541130699452488349362157278582552819595140457895304094430519714025896368510130091388824151933234330121475297311306931471835422092555048078806587449142865764843804084063386623228828188124406996520941463716608467265728757864142048239792398077729690676018874184025736687658060583997733956369946459523728464939512681447834455674456081770500022800532220793076726388918373103355600300952416962497131972841240460772549216129471212522158468572923567850777672670292522326287962673985800860945771015787377975222552751887240946334926952212169675503521215199541123559713756936624695186543584429742165435205982640642189870653105596144994955444732212553194087132893314964490574634456144415792000437655003672716429742029446068246134882156926961392157131955664951318685092722289220159205991711191926551910273689320816341922336484842867753882848337273802133863429834924643458965118077557885289479253836479385069104799093589125577473813891228970262562752104320873870742230810204858356519266504816150692225356528581607529428825980149021978588871155048088589039866300121924245545100383782147740418609209573725703625635124706039139905816188238955561400331983422546836167680789635011329492551127188954010443450219335114248760694036889560850141216191866822897133655611548532642)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3763492480381408793662777598587,282921259470781905940783742,307092839076423912867734145,10385851615280202795499763614622340,766339855027875597398525294812431597955786210272354950,2264846169735365057284750591048585334599315870767456574989536867525256,162181069650534073026924064439304200841,914759428853332211567035061310595168084621,914764083017616094856842591297707904377486,76740609689152123325471802795590190021370076380908698570334865,272039156062703967096021650,252695751986476219209360019,2367224277700580879266473058964,288967954928450468375175830,20771544757311301860260134815802009,301056917940662783750447770,308311358410152487914054299,252695752581001947557143199,766338758946249089618397888331878497288780802570855072,272039155396120644710310561,214005698540230395326374562,203116214722944002122064547,20771693301650584087697308563808932,156199705988197485879369029912089600677,37487819605291029799590,1393966066731850725833964764488370253734567,299847253152285948957172394,149552430006145242031668817376044130987,232138551825778662972859052,2287990063621260711210505216685,1393966066731850724624300894942618077897390,1393964740505938745001002804637340838142639,20771713057915590144031551116288688,9244707590550932367787410599619760123633805715722187580081,1225142812747953738185528240221409256940210,18499667229615485884592015654789811,1393966066731850724624300894942618077897396,305893211316773275550622389,286549217611318491344020151,10527215014066352866605295750247895894043402936,301056917670446806108218041,20771693282307770973863241768510138,170161711735163216163099935720913248955,18824344281917985924757045023875772,20771544752475155859943849087738560,308308849310788272138166981,170161711735163216900429266714010854087,1393964742534358035231750112618714414457545,11062509097488693931206457606619922329529983690,2060125676673878196547737526987,305894244352561382026781388,1361292981308091723927537362839949007921870,25732797665008920454062327072005523474445084889125230000832018406119318235,628659079673799080498073293021325624758970891102920375375108219623,1393964742047530683515466000483927205356267,2367219441554580562980744995564,117293000143170380391539237031206561820211988800238,36750094003724708782831,10973208110055418268222160943273070591764505328,2466248593722326672720104006385,20771653705709264727760941622764290,3486193909219849949115162043140,93547211605759048801142002523889458444115587113774,20284657932486665673476864577282865,25962128096456822802563099506811703,406215605348722648052933432,93547390322095374143074246046390041201356173484863,14317993181539352956296823249014450863127929666,6277784244967687295292495344498105205843854285526413878083,93547479525041608337676404376567632910190954947478,93547479318149929249745818590835871591675882382291,1393966066731850725833964764488382064894943,766340949548422715368355131246051554177754080772105191,742385840693990145313567302682274959266196385650844652,28272990844370778360889818804452468317404260824794512807028871387730420735]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14327903730902865265935772593233330341811988044260595103855441102064573301113649998386180081733410689800702633979572731881385621560551550306229085892200689830811316546477153583223318785991452769562508339047608666789313942447871208042340994820048838064888072902683976697120296149817108333426179316236385801717975513715475883383572047496087657688922215536355270352812803260401486520561374244094577724918295624689701354954709929527109028395769008799347287878020175080789736391626152325471236877036272126676336000488048956784844874916343936453216076336098906899551850854956200608629166217535020364568976720368308908591855971351519093693734540412385080910578047701508389914114274467631838750298110957463059397124158387251099268600849585818200046665651874718433838102293096690173924680083551134891346201268699358402160767397131537290529433072061015378712673542550856671186089953086574494799575171470788721560107647308346768052288962526120476557226918409643103440240272570711285608210715120211539094113000677947538440998400138430191081194754999267945637918192510946455289155875145845343773535953196976432686027838865358532537645623113618695380457272507926630831239647694193666589331737651030099359086549190488389242274501330722916849303791532368935364727688972040682465097578939523724577123170081057444333950401090719145000534471417738940937463565063776107901279194167999650468917831227391410397789244095138359178465187309926551756701676576190483690133851269957314583637408961218363035866067977472509539164259626129543901385981633477947025205121584879254032717170599085187129149658132809935039335209455957518058784668159865463010357863804285557098249610860666518143644543353744307656304315376836748955547668937063740792209135397155785917535337934920163565492047119751617341023408852354861147955562333601495180539842747804697311897447764729703612897749383572912276173939245185471879570455947039712142628651225007493480543186585136413055576038593725683280257098909546758326319735269437133217026064267499254854148526525406689998640129200280570506736807924191136873226485341665807877369402615479801239231464477665067360991446795740762405593804901340637384210180473124500300814917122971017825441866931152545103514000230837346246909705256383916648206517789970905052044017263313863660918288755833844536899402710866741163699243988901468895748351549562272496558136199766510767668166838500979600414305772453370832760737932770665779894728448408902419974546306866160861963626671580204007166091220757710332624476288999786307586451320121944524865772155375325169848522776843448363741705275456408902610306287398753983487962058571140127411614061547455928300249256631397187553612692133298664583522852245514026004428281616779381113119239440174149845927444875267115009666617774481152099041987184782834509594550692589672781118388395793425573481196089557257368714916145814915041067680953164569397732815789410034729062378505365283730937373635929224542328943394459532977673240217038744926283782968316945724173335470002040811020939015892018600835905471396966781215166722326894380666783374810046549270585174191060119367903477878145977280301812988279849279369898918558825970998649806621319340862104124198601888452764069956920429852)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766340952046133403516938873237484866073950222720181586,93547479546819679820616466038223607785824120481137,93547479214701431168619697324255333685290650051957,11419370021325858296950646646027262384032458102,3723878399419406489255348446583,170161711675723955667182533876775134584,18662085013552287126992737654809977,309522350517454505678579066,2270475617390312883045723338802774441502075,11419027014041464830151101849765666859374617980,766317930897634753647393393486063567448239927859324285,8729597494721673059657740495116725454121053747648041493891,797427328036164207257750562068478927015318155919586215157585371104776793784269036579576543400609821828490,421298986461989858570000765199787343710391339781745130789160625589,960896411993128681145454187397952727728946895712953817,3343349361369314820656550998658887852069354162573512176758992149947881,421287737797597336405577131605652172960821041695485124252982552051,34131089994463431631518549411455436950477054044265658046173220991352549697936520885533994750290473218986050309805692993218047]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14450599194269631638321447377795870598877443795976624726835005182701309682747305061759909598844727174869017096415046578998241660066139497003913756328451765325751481989218447677331071101085590339144952706330479724979562796386632483434113381628770977988236033805736962546322884723595040970192327748892542858527924897967514369494214569164733372844045081217820067997217633976728172384501335041605425569176406819263618217369611025247110090693368343461375329649064387318487157577030279464320733318657434434003293095254765947387080398437819125256491378845856215128403123131009164950842200608512357618606760782232967182697636375770628690939197279398612670610649730720885299832634423460052136637241727935113350413319987557177017272097928669394123796898195058846638636425931212874509279621574319320076498370110623303994821919546358504433250933278545446298680425778641417598151644635371412533146195437367143576435525417708062201263229510932748799486486394747236267110774422226301182178559196679579195718211057646197334463753348407175711585575961653085875932308376591513716829377134205287121165170091341440136699480409469064222371904009302239722592155276337665211645269624268959680570475042908548440987160038862152106297077242824677051847392296127309255107400764933438187020335713557128296555508723177276136872292053648759077270983906073128011640328448863480796408259459394243743419521216900167731959729558307275262862034129023587675631304218881775040828052855874299691008339843825748746347993033474743569743452784589256588093809325069821761316123270227864544879748281683263979245306404941069322130093698895468924613154989415372022797431111574079259877481251547722765793370456354624681073913653622525344059835532218017869735082681158062863329409868060994632109992455584492677127590887847180489637470046610493571003035785587846683383334079890703107999536061548955729089013562773977831995368164345571259013596536178954815266705933367313646860063102450493099109342568477540279097956080271132227793997961843718399477586429180301041771228531385964413717002490833208428537433284895369357066538458602851425738846843820526201265327346305168116086358943335300618450036083250657315047414788315756022577671498937455429332401955101817943917102064107920540406913754268253422828943814489245470536863390800290872637048378487597606608687263325774207950981112764354970403948188761314837340543301546423437113921173773510514969055207391289370088359455903295248395842635934260943000066750584805829557524462744746154985472529537546643018831197848600559059172291859933411603472203352225958133843668405014642311332612971315445543987956969249425093984139871895844961861484851792859068259098361661992493266358135615875186800923897596248381588201573259407429016292899567442949097769849458823521791031440778912012011866938079134337381793885416445340095924623832876661159379632)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [10200793216876420260181777243542916372054121729514600900187,766338392098968795053225704031842438487381530469738436,3451291181574379288958487089835862726031642811359797398629670991439823,20771653708127116907457343655258065,1355834502892062097043369742067661232416724,6277859087370587194241524344004583094295625716579280627691,6277859087005211784908798614453661886116554961665297491967]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 577491970976496232823808665247797495340203864098326145043361391698902353995025742904261399656153634932117521990117332338858854515691783494024878057224404316792462146179203810198212306970492068633229365679356156257474576792548900387838087834039418646961359584532440657608869681643024405123784332426360911992783498864439157059000654716654217586760257762078653784309858414749968293631258701186869590540452487149617357110853356007043832893692305768500344971408425226259036766100718285271596066261889753353097871541234547253001552412659652050766650817688451635267149039730696012794428498484762143641081500161228135349560028763908058504265912078837508688264206720545080621618115731623296339555836760621534460721139814070142545462055853403978018267393700562427479389702891937607934153400261018028508615872531109058647258687813984174982397428596971653042370271106141844293667790045030165922611044380199252321159709762987292910383430853332705705156331602621538847038710336237014405714418234925878333987828024355426082631790318831608285984700391061639686228915347916303058794087336961456355750855328712594848104700577659547681298316020338885363411490005642057906814861014423976312096567718941383863339722639829252214040552604760824611383192838872008067652910566520979405336877292104934279585747840805434061815362743469420560924565672707236005411452452374104714779907741478210479828089439078835674945027814288719903367203426128245934551531484427255825732425025238299760363753889911146983416880124319809813488188961198730291503443284555480303434271813454853693263289025281027237851162388380824929248032735128923671134097753456145617616371270777539254137261045267312625193680207924859310001635353712247460857794505564478254102339320377886423826465379544150700525812439452276695916698356713146351031757304726288760396055034103542002121496762625574022894913326617091448125090724292864977096500291247828015308056500815618092436168960816069873584308050544960670805375372704375201385842802939315247485117128631501775364675120698645463467646921026041732206012214846257863822570643955698046541722027977162225105709881379062187140465359221414328350977744818781322974372072985909602677087653696905985143134124499006813493691748221176144670474804935671025800848841849950164226898690030045080121507170723761149165382723760634560298859885349314808489281209861004397257207364939168712655142542063437693860480175944834642339764400980012898174160677997272266686587165000039716672201924247504629930711244756646916779300169980710829663305473594603299749045422410796311962348325087370227977166545806525659273676325098764408643615259841068221588375329351081741630477221873360068668548074827566292776586113831195120578743208079227161920182786618015494261380036899921125814937880252313751039930362891609530121105490134858783000197)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93544669299027679888597826353279244051281243023674,1274166735155743597238513702941118646462780,766317930897634753647393393486072274347480313222146375,2476107384224474260752938379592,90623271601784285938171226787235660291250450311506,11419027014041464830151101849765488737148414293,11151712102876374249615460262924279935176812890,28272141500726619175604124566433666305216268305144716069622401877544577373,20771693301650584087697320643406175,257528946778035871609039200,18580549281233080221712042777913697,766317930897634753647393393486072717069368868576962921,766317930897634753647393393486072717645899989624564074,766317930897634753647393393486063567123969757693127022,4314012754481899964483127991054746558007237967246294928881418941278575,3451189148037917379834487862113485985869854938957321260527878256470384,231605383173952464286548988448224415944588687563865329487974723255590040676721,345608540674826960786882245711058295698211207004209743591848851813392223873394,93544669299027679888597826353279244073271475579252,1897311298961018587435409313367856973447398277155240170595968371167491612101060984,170161711487507503589518493303132399994,68698918429723767529494106112278931974338221713805,284125314881619705537735066,38483145929379770704513303782519413814749251306994646626401308914677376898375003210191277911412584571260411652544,231609027349945109346703541402215997645167008342684681781171197548477463931391]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 34510955059270801111783914558928978664046261274274507264185577511298570888405047806327731987703627713801066980764636133762829527745794350379197576625612309679352689957070127427724033761631748492662561368228949361815159462635520477987955473459996538676706730163761175236895815938347479587246299258544704499395696894706054588531129715959747233022466623333552814142898724716103881218049228844409815565129780777421912826408625228105611547126587037901998689110577768428290794949336279077769266419911234373563397030487912652195066999903526305411247700139677955589059507988098989736481996620085068367775780236154425327461433501338240885406066492215517885010175923820531633773508141297915178011674989969604009453008186617061860218317685910550528093652959289234656716248621554573868955295578259541125929930218525040823284482034880549449417728082756741492631054667291525734399472370202548871443549700329218129360717374360820698279112808033882914734771343059520216779360498387484990157842459305312453727779882719112408723600517385947094577714629153555438850787332825148100553878215931142987166095887852253441155608488596033975061362890008914845357777442700135849200986527920541333520631300851250530475803490390616465135935280709043578516695228976500360615257960204606765924985730900687174956869548240570794342528277037437572047185504181234640322637165684759331224598926293665789905477881236025596573552867109741873970716160190633924260324050231275941004357497957241473719012569474061048724643526538247586334970711708392718620785614146126001968496329607870451340454475725114085856343610437814929498138319193028117865374500856802940011073637725929349502385609506195117993673838330717287150216799611663694699151951823054890675520750367431471944271961449244874982436237677790008115127063945400045420950417229025596411189856404889118872403515917765420602135078897654116119696505057222283221581911353650581701054908827706347518360960795726566765534947601402756289040141073614276284114950139915452992730338629052183332211743063861355325787922293900377128279435599896299677135491474264663746261519885056952337359413350706734865203807741594698706095226842077942632338664010634000299618431885356260683679007814585191848664233187242073281182432092462957850943343606976552261828810985731524514872222054381442235785191663886058024319424426848147874483139671111295878082018597555748697352208189303056017353745152333485478150261136707695210221775180295130885816029396539720086165305419043799533684490478486394106017490725523514348301325615565669676946938051975607102893592329253026181174691008063296670164560912936010018648887886830772721176943408882222725331963266158622466592404623443035955441257966079446686742279896298165107907781154985136785922549957705897222942535452832095954185441700933779564901436831015402268518937850999817762988145489876234607426897729669923271853341705513178501399472409964281323036956296136875614124)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1393924196049983499774304425020201261869754]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 187 s13 10752 (Replay.Compact.unpack 187 10752 25286924930013909370307690072949339936874609939055064755269256206597155212073001084280441725905543625808414065436194938708315997401618488747633076499248054347173829292540956888355155488318097461776064131234984333365528675735948674139560703867349418552230533546659977182355318400746710548609270704751010905475045221169040799476321061836926405687301087317539463991116173065660476262598780804257947277011360706646330325641240182455671213913797344847866809011196499168584028752869931761950196049684614250632926381985134455278844902785502665496997623195408430035900467053993678581909767081218248379762916833290066600705325016152212274450334888413081892295829211525448565714128580276628846650315927543816100332539906082754544605279315965709979471263616694337162783972703065265484842281632176002852611348924698507967221039707080131530568071615057701764947919076413912461647701737592827541021960364260705891215132301436740884437262348363694791569598963593667151258541386895869148416117214913716680173842426123086642847907364556444660711603963656)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430449208494306340383174345635166717012292378318713288392704 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 10938
  rw [show get s14 10938 = 115792089237316195430449208494306340383174345635166717012292378318713288392704 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have bit9 : assign z 89 = false := by
    have eq : assign z 89 = true ↔ Seen z 24 1 := cell (x:=24) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430449208494306340383174345635166717012292378318713288392704 : Nat).testBit i → i=40 ∨ i=45 ∨ i=157 ∨ i=168 ∨ i=178 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430449208494306340383174345635166717012292378318713288392704 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430449208494306340383174345635166717012292378318713288392704 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430449208494306340383174345635166717012292378318713288392704 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=157 ∨ i.val=168 ∨ i.val=178 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
