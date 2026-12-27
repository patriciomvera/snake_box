import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 11545476112387) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 22541666230281) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 92919001391241)) (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 7526974222789667537028)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (.fork (leaf 44531361882121) (leaf 44532435656717))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 46730922074131) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657363) (leaf 99516071190675)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 17044108140563) (.fork (leaf 30238247673875) (leaf 47830433718291)))) (.fork (.fork (leaf 30238650343447) (leaf 47832447000599)) (.fork (leaf 30238650327059) (.fork (leaf 47830836371475) (leaf 47832446984211)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (leaf 48930482233367)) (.fork (leaf 48932092911641) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954912905) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 50029859676187) (leaf 85232590957989897477251082))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 102814874558611)) (.fork (leaf 120409073885339) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51131384602653) (.fork (leaf 33537050976269) (leaf 51129237020685)))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))))) (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 52229017165851) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 86441664369572064459407374) (.fork (leaf 1318945) (leaf 18144022470681)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 18144022437905) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 87046201075363972919820304) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 21442960056323)))))) (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (leaf 124805778268291) (leaf 98417767637123)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 24741763391523) (leaf 29139809902627)) (.fork (leaf 55528088969251) (.fork (leaf 55528357404707) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 8412490009117514285188)))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 127005338427555)))) (.fork (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707362447494) (.fork (leaf 8486322024707295297670) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 58827026571307)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 102815948431523) (leaf 129205167038635))))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 1417261)))) (.fork (.fork (leaf 24741897609229) (leaf 33538393350181)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 97318390292645) (leaf 97318390292621)))) (.fork (.fork (leaf 130304007577771) (leaf 95119232770189)) (.fork (leaf 130303739125925) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))) (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 61026049810471)))) (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524510375) (leaf 131403519221931)) (.fork (leaf 97318524477583) (leaf 131404458762415))) (.fork (.fork (leaf 131403384971407) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 62125695688721) (.fork (leaf 26941055115281) (leaf 62125695672361)))))) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 62125695639569)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 97318524493969)))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 8855234388183685070992) (leaf 1466419)))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (.fork (leaf 93091568007182266614972436) (leaf 101716973740197)))) (.fork (.fork (leaf 101716973740181) (leaf 101716973625493)) (.fork (leaf 134702591025301) (.fork (leaf 134702322458773) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (leaf 66524279136281) (leaf 66524279119913)) (.fork (leaf 66524279021593) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 138001260044443)))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 68723839311917)) (.fork (leaf 68723570745373) (leaf 95507501207548606221221916))) (.fork (.fork (leaf 1564735) (leaf 34638307647519)) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))))) (.fork (.fork (.fork (leaf 96114251527134608856825886) (leaf 106115691405487)) (.fork (leaf 140200686117051) (.fork (leaf 140200686117039) (leaf 140200551866543)))) (.fork (.fork (leaf 1581121) (leaf 96718788228420168508112928)) (.fork (leaf 106115691389105) (.fork (leaf 106115691389089) (leaf 106115691323553)))))) (.fork (.fork (.fork (.fork (leaf 106115288670369) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)))) (.fork (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 70) (.fork (leaf 198) (leaf 5839069255)))) (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 6912925767) (.fork (leaf 5839052807) (leaf 6912794631))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927)))))) (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 48933703852103)))) (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271)))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 59928551710789)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 130306155323595)))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62128917192781)))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8855446076609906933904) (.fork (leaf 1728595) (leaf 63227757764691)))))) (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (leaf 133605361377491) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 51132995624981) (leaf 51133264076821)) (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 119311307530389)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510330785941)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303)))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 123709622395033)))) (.fork (.fork (leaf 9150593986187843240136) (leaf 9150593986187843240088)) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 52232909840411) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (.fork (leaf 68725718605909) (leaf 51133398294557)))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (.fork (leaf 53332690034719) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212065) (.fork (leaf 123710025113761) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 63229100089443) (leaf 133606435234019)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681061) (leaf 130307766132933))))) (.fork (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 1908841) (leaf 62129454243941))))) (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 132506789388489) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))))) (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (.fork (leaf 1925227) (leaf 61030076801099)))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 130307900137643)))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637)))) (.fork (.fork (leaf 139104127639725) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))) (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298240007367613317292) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 62129856929895) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 70926084202601)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107185) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (.fork (leaf 70926621024345) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140204578824415) (.fork (leaf 140204310257855) (leaf 9445881521099734106334)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889)))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178765))))) (.fork (.fork (.fork (leaf 3326221) (leaf 3375377)) (.fork (leaf 3440913) (.fork (leaf 3457297) (leaf 3358995)))) (.fork (.fork (leaf 3391763) (leaf 3490067)) (.fork (leaf 3178773) (.fork (leaf 3375385) (leaf 3408153)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3277083))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (.fork (leaf 3490077) (leaf 3522845))))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3490079) (leaf 3522847)))) (.fork (.fork (leaf 3244321) (leaf 3211559)) (.fork (leaf 3227943) (.fork (leaf 3309863) (leaf 3326247)))))) (.fork (.fork (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473)))) (.fork (.fork (leaf 3522857) (leaf 3244331)) (.fork (leaf 3326251) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3440943) (leaf 3457327)))) (.fork (.fork (leaf 3506479) (leaf 3522863)) (.fork (leaf 3391797) (.fork (leaf 3522869) (leaf 3359031)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (.fork (leaf 3506487) (leaf 3522871)))) (.fork (.fork (leaf 3178813) (leaf 3195197)) (.fork (leaf 3244349) (.fork (leaf 3326269) (leaf 3277119))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205)))) (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663)))))) (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515)))) (.fork (.fork (leaf 3342667) (leaf 3490125)) (.fork (leaf 3178833) (.fork (leaf 3211601) (leaf 3342673))))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3424599)))) (.fork (.fork (leaf 3490135) (leaf 3359067)) (.fork (leaf 3178845) (.fork (leaf 3162463) (leaf 3211615)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (leaf 3441003) (leaf 3457387)) (.fork (leaf 3162479) (.fork (leaf 3211631) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3309935) (leaf 3375473)) (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (.fork (leaf 3359091) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))))) (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695)))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943)))))) (.fork (.fork (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 11677319175))))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12214255623)) (.fork (leaf 12214919222) (.fork (leaf 1695751) (leaf 1105999)))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10469212171) (leaf 10470121500)))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 85771570872336)) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 86871887822876))))) (.fork (.fork (.fork (leaf 92369446043676) (leaf 94568469331996)) (.fork (leaf 95667980976156) (.fork (leaf 100066027552796) (leaf 10469629980)))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (.fork (leaf 125354795368476) (leaf 136349911810076)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548935098396) (leaf 139648446742556)) (.fork (leaf 92369580261406) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926))))) (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (.fork (leaf 11274936360) (leaf 13892911144)))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543371820) (leaf 13892943916))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 136350985551916) (leaf 138550008840236)))) (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 11677589550) (.fork (leaf 13892960302) (leaf 116559910174766)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 35] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 0 [15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [15, 29, 45] (by decide)),⟨(m.upC 13 0 [9, 5, 29] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.upC 25 1 [24, 27, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 9, 57] (by decide)),⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 31, 19] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 27, 23] (by decide)),⟨(m.upC 31 1 [30, 27, 15] (by decide)),(m.upC 31 1 [30, 23, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),⟨(m.upC 59 0 [63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [60, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 46] (by decide)),⟨(m.upC 62 1 [58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 1 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 15 2 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 5 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 29 0 (by decide)),(m.bitC 29 1 (by decide))⟩,⟨(m.bitC 29 2 (by decide)),⟨(m.bitC 29 5 (by decide)),(m.bitC 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 4 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 42 4 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 46 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 52 2 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 0 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,81366276542479,151735020720144,151736094461969,81369497767954,151742536912915,310099059052564,327691245096981,362875617185814,327692318838808,362876690927641,433245435105306,362878838411291,433247582588956,433251877556253,59379265671200,332092513292321,340888606314530,393665164447779,464033908625444,393666775060517,464035519238182,85771840229415,94567933251624,94568470122537,367281180872746,376077273894955,376077810765868,499223113076781,393671070552110,499224186818607,23356280880,27651248177,19596021810,27651706931,23354118196,27649085493,55572729911,57720213560,62015180857,53959954490,57720410171,62015377468,62015639613,57718050878,62013018175,178140481753153,230917039886402,195734815412291,230919187501124,178140479787077,230921334984774,230917037920327,459649822396488,477242008440905,512426380529738,442056560644171,477244156055628,512428528144461,459649820430414,512430675628111,477242006474832,512426378563665,398961164933269543421546579,55572861012,58794086485,63089053782,55033827415,58794152024,63089119321,63089512538,63086891099,34536232497912903700573,178141555495006,204530908565599,178141553660000,204529834561633,239714206650466,239718501879907,204529832726628,459650896138341,521224621297766,459650894303335,486039175204968,521223547293801,450852653797482,521227842523243,486039173369964,521223545458797,21745864815,25503961201,29798928499,21206896757,56109797495,59867893881,64162861179,55570829437,32174977212080062009470,208931102888063,208930563920000,477245766996097,490440443531394,543217001664643,477245765030020,490439906529413,543216462696582,208932176760967,208931637792904,490441517404297,486042933760138,486042931925131,490440980271244,490440978436237,34536448719079703908494,244119770468495,244119233466512,244119231500433,512434434576530,525629111111827,543221297156244,512434432610453,525628574109846,543222907768983,525628572143768,244120307208345,244120305373338,525630184984731,521231601340572,521231599505565,525629647851678,525629646016671,516831405510816,31947657377,33021399202,31410196643,31409672356,31408623781,33021464742,31947067559,31946543272,31945494697,33020809386,33020285099,33019236524,26577834157,26576785582,22281818287,3664450022650534889795930886320,66311590065,67385331890,65774129331,65773605044,65772556469,67385397430,66311000247,66310475960,66309427385,67384742074,67384217787,67383169212,60941766845,60940718270,56645750975,302267762492004626020765888,274910391472321,266113224184002,266113223659715,274909317206212,274909316681925,257312835670214,556418657849543,556418657325256,556418656276681,538822176313546,538822175264971,538817880297676,279308438048973,266113761120462,266113760596175,266113759547600,279307900653777,279307900129490,279307899080915,261711418069204,261707123101909,560817241297110,560817240772823,279309511921880,274910928015577,274910927491290,279308974526683,279308974002396,560818852565213,556420268658910,556420268134623,556420267086048,560818315170017,560818314645730,560818313597155,552017925607652,552013630640357,218839483159155665702949096,4107749085576597738,30507002302834934255472677865918699,18986355933254525002403329350701294,3723878398533908715133967536368,33649887875507965694194,275657520292919820109484275,33945864616760112255222,33946116849130403926265,374793864665728548109259005,295012731564574974149791999,2416686261896018120986900336896,2525699939344351588941450088712,218841106616742743149580555,166168915966501173129046270435636941073,295005647204103767823323412,3367337155829698736959615799578,30506011840789485172599468301488411,311907879299243541086212381,23909610725211147211038,2416152864,4026765602,6174249251,10469216548,36780085542,38390698280,40538181930,44833149228,3490025774,4026896688,7248122162,11543089460,37853958454,38390829368,41612054842,45907022140,120959970414909,120959969890622,411265941475647,398071264547136,398071264022849,411265404080450,411265403556163,391704363136410020340699460,391706724319651455163306309,31289353326164871090502,33650536567599693697351,33650680682787769553224,394124871286943072905269577,33945864629959086248266,191337842970955,200133935993164,186939257491789,472847183614286,481643276636495,468448598135120,481643813507409,481642737668434,226526510551379,235322603573588,222127925072213,235323140444502,516831944216919,503637265715544,37635807919851809476959,93181881081063554290827707446968378520659747344738,257527913381994995692802406,276870726549865660946780522,2416740668871139603660973150594,20771693301654273454557253831692683,111947714956,110876397965,114094936462,4209126706414113260082641113487,473913975381508598435877264,2476177510334555939557612818833,494455678061052546466845075,2535534551182010454857556201876,116241895829,1911609144309572047241520648598,1911609144309427916660282003863,102822875544,1911609144309572045046792851865,1911609144309409902263651832218,2337464144601039569515252421019,116243075484,2416744296976998214624686018974,3793203039553154290014651683231,291385511383846930658562465,19797493857452180194914308276294051,19797493857452180284986300823703974,33650536567599694778791,31288614639056880046505,3268312835528038054057002471851,126291426936989628764777006963582243246,102823137712,3793203040733890052314861670833,116242747827,102286266804,113023685045,110874038710,101210362295,30550979072081988686266,113021522363,478750269027835068952154556,304681923214942141158134206,3723878398533872666537954611647,102285480385,3819501137640591811,3070237586602510439716137669061,101211738567,37783490022612003590603,267197401387339808018534861,113022505422,3773381488715303467134851617232,27747218134252147839442,3783299521305122794240196153811,470287788290532664729211354,105505984988,3367337156862788469287586763229,8600633083084023788327799076557279,470277161668759962972721632,67797605706495997883648211980384342500,3070244840157428127491185906149,102283776486,680645826161727554313344698854611398824424,2535534551181848309879687385580,24015571433298488652639064568369645,105505788398,3723877189608053071708579172848,70456386216624327301416111297609929201,102823268850,461828407236833154376339956,3763492480381354750471275680247,10304702164991478401066422056653304,111948763641,37192869928888724754939,28883300220580992939598538756723196,84416120145519759251544258980620276223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 930631938430227397238292442517813078524484089410292149878269980832714644605995341547703729534139458953067890626400165094671023620680381395998956169553782061296481446465178034881795627909290076036593961424941038666892002550327756799024859474317020537043116571511114490978416923668043245386804771271034929961262733374397889674442612390505079352773627324733039390819156574077697181518705835048169946416220990792217944226745251019454399429484995524578891957844309441916287955192310473465381692884955872156877078785401329421081341806982133898710081059668972272935690845413431272556555660760961030183203704925728993219425645077557428909176587230175353714287262398571348960888071205135634268080362832961740816643549867852988241427643361092777783804237695720530804799644821908246542726615909583402362064755248437895840691671002729534985457538082915898503682292137429447523150352627736447671507404826534605414343794541621745138987561318076722473387641057668568582605449336160012061567769305955774999808606849213886969938756379107851875490111283669751797707510930438330504436538564295729744672139698022482980374957024651628790768349517493448805810642996450251375689594915885566960957064205620513805417007010634059619226949862916232660202201911347219034638574482584244060829042163870647713399673523285010969546263506549512830722078131550738537112627581317668370161406090832983490238518905636629622365317524390622364008453447886550408178498411359079284724000577454909668258783731153113404200948959912188901678632973002526003510671736275109504149552663811105711637890056135286252399889622273729020118953652884394773803795417308406346030959284432831886073775186459990515438225042530973260129204446461153594802150509514656703615019435729378683589979541371608469850186134551889064390200907037436633037324117343616134619117408949039179671772648815828781327244815678910637200843845416590992302614550916040174148170151215988729877757694134855499580488676754462830829303791987840001645106146702132193372589099999923329115300446188286934699547010958454305714804728962911974963716323754536089188675630159309028374962080172815655084273605462886959041012469668250422603210814472035563579666179205739195098916941683726559139357187498467052852135153259976001523302688240755056293446955596576072277595767097365669702307499398951696337369143776359982096541281716354706541642894940312582348081819659628494530907780178721886336788869031477041118673234657755551355962581699726479819149262959727868917643073656458821380392200412781583463899825074759136412510951872989579171402289989853583976234980310536948420373292164751305550093472070946913885727343984043907986924787474647610421799796614354687141263278507752587300626870186207581033093312851227213612870580392409634914685848386729966249564799142943106663453822867103811153305666232559972476565132135813008232199886077342585097187119360761275683980333618562786798681151110079004623261069514681956839339753197314114470193126530015642982937474562869292602740566717094833852989031699234899144910931191450220995648506879245309441574510925647025211632444325595333354329432840496583633865937747758108911658346261831321155986891695132074482867723075731483361046580291277568497179204084450589793069970559848204606851389175023016408354736074451193569112368129612338302641263984048817630400461337104817074951316004932934717998068457336116148299456772471059919403508030488723848046712770154493026540190316368991299683624517190777369236992583880858497416929870911426918111651519227435509293009729750935942187990401513544497236187360947125181765514754462780164340072096195908167590677762174262926008712004401539349715870050746979612843547329236112713237547042421837078025158347988976133497687885071369530812005740644047521776299999282748518335288801722296238369545601819016251867928586857374850882087587032512060202748732192070424886320163763876729698518146368124795694321817013493986203388794661356748180931762867238386665423593315946295606974836925247916355721877859445242633621280111481091287502575210148849635702681532868727077083302008100069916157416248518373019130680517973487235851221432957010240024484662845186715719859671178090809347472670135736993442866046402092052915676640568730461918157841523330384744194610145466447036141566053764717994012799715826849940504578)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [10304702166201142054406405964435968,2535534551182082510257940075009,37783526058004213338627,102286004741,3773395998924588214412358717958,37192671763905632932360,83493163530,111950074379,4129922732009881355041239863820,3783299521305122734857978089998,284130628156466261864092175,3525797111177821447951515521552,1911609144309572040648746340881,2535534550886862543085429068306,114095002131,102820712981,2941500292524776632087035253272,102820975130,203122561411852428332896795,284125610047548079492993565,299846219936483630902153759,3723878399419406515654096589344,32616672055589132177955,101211345444,34536232493505190302246,114094805543,101209903656,3733781915305984538622387294761,691534197451538212190534726467527252087340,30992779768966474831232562157818414,555392668548685884668290331002590109766192,16815420743458435572145318164672261282710884920,75729922594317519256485578309858745209281148339661022053995076,36602664210315653419590,24501695552863879513411458949485128,23203690671332491853376231406244426,101212262987,3070237586602492414317411734094,24501695551654658545891650421953103,85080896432399607344424866670119424595,29856974740725743986936139547644500,3793203039553154298817187156565,696982703330798953933988280747377105998425,28558900509164714133691707377095258,2357267558304590876233798455899,70456386216624323759461067773664432735,30506011840789780536712606355067488,23041728506159402222755218484400737,111946928738,115170382435,461828554846790351815905893,3367340786149004507199608328806,3783298311641415349487571767911,30992789678531565876414272769593960,30992789678531565930457468298039913,30830520495764186554687255288386155,250273620774712451441103475,116242420340,309520579431803470082380405,479948568225676996370371191,479958604479581744309408379,400169500385016218778800764,70457359891139638563532955323616924287,110873776768,115168023169,4248716608564269051576838656642,116242682500,24015403004544226530929624579445383,1911609144309572047242594652813,696982703574227489305465605738508566008463,30506011848043778176258150432543376,24502240263406274219370601326875281,3733752895034952956850416652946,22716853402797709424417319644861076,22717170333583424789525594194350741,3783299521304960605267365434007,250275686990227881483047591,25151445798269497118827035401425577,2416735828444972180940004954794,114097164971,4209150892753042071183292895916,31073919316944844212372974356173486,29856974740725743986936139279012537,766340221563206808005278257210771057669272671270245080,2535573239317157325638770266845,3733780710070000138491606799070,17282663238321195598802510254215913,115168154346,37635771961429442106162,2047375332365407694500056957029573159162675,253228318989209752806616308309103350585,2416686262338794028548527788858,37783525989826707690301,4129908222390964493305439720255,2416716485631858346873209000768,6277844113555606521966073030567180784578951020678875222936,1911609144309409902262846526361,30551285376239678165915,619653684052821741373169452004731760038810979799569330,2069079638104417353813170523974387872732091,195868859424670205243167676,8544852691112934084470382672576231237071538927235747914594409390260497672884377469037858620216298,5076098196667355446287211245909069193944896856994502710271]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 140964252823605998210584643941865807421387894452446451550152453337522287341938348753138929483459086324269883452291254422792952143446726172816078278118758693195010058049266027231581952272947133595426806705022180436211603087188076908642615953674373141202846758111966732618566663131487509545504694086953697939159996967081501962539774280946002536788413628079186398987481953689071530999044589916232775105505061905813435808177356067313510988200289396175470145450312813160492885764325182524317742932075571868078542478490581546122054417604392678397868717750218688590536634717733955622316544152145764667736502259115602976387887878245510776559200644277570425055923186606639723558140795377376786309090336827302124172330037616575377318669211092496112700546721609802546564489112932982422908353504371435080252078414528972650661883174940749113256772198034899964968208389098964186755898931310049012504083142148620328184093593591981709995113425927987490461553353866689676983483481802951896016954337189125285285263167711655850996178695308652135793827081926555809369866638443000900890282190857176992866654830144846970004040046253660370338330934533057957949137759440599119696199862607205486274118015484038853016792992270340634862905845252032569522314674289785964868302404664456872175714112849388183147535786627463365700751443905394810159210409910075437110452266807667835853394014138425074312430515091397776605802716415890734741478785556897048187927080297499291199287273225371826741966209913588464361491399952666764570322962439095760508843382893782369024823835992575158185297720182008536925687262143153259212771147364463027453225252278208232808986321273156138399971897605528118643776000098749886904558639904320972760655274372094309869228050253357064422549374320128303303991713288378313144969182401949049576990217322661600520203713007118432327954562081156140949083553509712434773681476678312232684338926933192645343402701453494058614919112782459864640683480464488372369074442548315291670208972190005103136525671932420228877922603022368895793181989995223406222117898730107488631917435564945354349902488748212857508705266123535578199259711756530474815592647331050490707628855375375522604926392929391886920942942084691711570843325295698997271702171164070732703629993419664309381930584600767311943964647855577986950716507867900039956145564804435372279604704342102513205502857713151944377009589559449526567067984113671344673988020237372172997742863756548950019560490100401982987716110073027949667463394301753831692647754669121216302679497808158321379595164901852673667605281444490759116665507112306676750757520634288300814189694983127559302807103381070210605502208532235130895639932810212116796826573834464745520670937441108219951834066638828287350908099412771946166069362559097008489953957760932181256969235661290496370068108221456485523374564974941073681204213022684880208049682905056186195250125423755050755177487046001559151443939624237298905082071436652004330505677068573086188069307476031754541559326473245630253578016949360232469074854633578623607978823079943330917090782081022302376618724387735546284459773009404859638571066971319430690180954310217603236612)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [93545338348606890099523225418211364590753764906008,227305210955793596409877529,83492639899,27585315141253940271372237661836467,101209380047,766338392768018375592745804373049232871965015475262813,249915634445220475348229901442092897651,51428098978247528627946070931020342867634869648167540901058000,137392573017786683836981887905608194457225868907996,51428098978247528627946068937096991733401639104781001134216695,276871759909884336914339321,2773151319101256880726643185146,2050256010267545559614341387772,1127129523154458148186597469359567145506303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 96436437795804800803404184517332697228041036301286637379310967561991320309693695572732058319248817133237572496570013009269336576286759897542797138565097183002088462883280354451673491678692376469289940261519272186644362337220141015301300934948580504523163824888709355175115192201566572984976751678756310634864919768694212146551268971310719391211199826830116860797568912279990184308877273599382080766962954382116381321327195649420511385774999225179517907894200736036794817022205736309634916701831016810533327536529037047391933255745772738141084042210011943441525383752975626121121425174577479455480704136121902067901214615308170136517307178853699629634224641779193453585511568570742113541365873220793169864839409034720102179168022936455972095979780555804171624949954543693479324510461819067001726414480666889691804780388835247301921500195904127965461976473003706616941397423103018725289890740513375244452613412132051286597604945946019211471903878757776973686938899691533226148689784873165238003632225448496711244871400080122291318873348520452946121648996144250085657136748061415557328632841611726330360879989399043618285629743875060222494908241433842078376425554029345995606118125305331521374758463801501568698271769202215750593494046911594490001004085363696597083386305686926278458411357502903335363893522348718127992058107340179694138269295971444155196271673380499704136527101980583800512116075121586688914498302709455821049147592189805099340896827440655616663791992572629191720298135851030213057534727388590378917750081599449054263771971296774276443520923318553734107732603914609214350151230343525345319085121652114940685474811343842820195898868997694382434940371887248960473648749677421601565705760325223137758940165462021111612757432367023904748005644146305257093604786965233556042442869620291065051415762210277236584695767372311005177676052847071218845196153838714153058667616767607603783444495897231175477404243935208087575168991692238188835186379274155186655135812589298647095823935494713433223992230481626992784557829912211631750422585831802622393670189931357510768188520320217180281817170880700229853061679838318662436156792580696468462869592662789049192944722630191296583998886759667725641537713468266766147735823173964513647507843779510234617181775106732983402633895768652500079536332820051431932533929126917778465145267157185117070426081251942746669084538218334855537723359908347265502469107056359217370638303010579263611244063074133581405093001623506093890561304352494273447624248518744028016242575980209991716249399627550581865557881645671087810853942016109946600064791633248332657426718198284438585817541546774016690181906403344955867051218628844752353187488916075052056952012194390750579192810491013007222228224112518528731940893743741170555616688339657421243188)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1851261038411155227078280137773503155344903,1851261038411155169046298949344958621062664,1911609144309427916661356009188,3723878398533908723922275440358,3723878398533908688737902827241,25151356598886822673028008880936682,257528946796050270118876907,2535534550886808506484554241772,233350430349688099058620141,30586745259800272914017127693326065,3733780710070000138483015849714,28558900489821458297999871284516595,22717170333583424735482398665905908,3763492480676610742045980366581,3080101211478870072072065390326,3525852721765523720893554038519,3783299521305122734856098256633,3783299521305122776637540636412,3783299521305122741453168023293,102283253502,3773352469772257303686535321343,3773352469772257303688145934080,115169990401,28558900509164714133691707108660995,3733773447659456241663342319364,24015403004544226548948421135439621,30506011840789780536692826153064198,249905248999747463862172501622948337416,30506011840789780536677421714020106,30506011840789485334709255623972620,2773092081588683954088936249104,1393961415975388034464115897991914354939666,3367345621852282965716307154707,2535607095586705459660727424789,302259497341767517109327638,2416735833167861145130045183768,3763492480381408725488492255001,2069166696128345225447508863902661367043867,22717170333585490824875045145941788,111947454237,162184964378319173067663356096038967070,113021064991,3763492480381408776077034002208,374776154674522877107836706,3070166259093691429063660082979,27747218134247849236263,27747218134218052376360,295010370093037178250172201,2079965361398698948907810527018,2476177510334501825987165656875,3723878398533818651929728489262,114094020399,113020540720,110873253681,24015403004543193405159708329285426,302259497341767517918795571,302259202175810550217938741,109799774006,461828554846790343225612087,2416716485041508486718147041081,4169536812676645655884194387771,29856974723799011120428926998320957,305886274800611405442914110,24015571418791378817272311907096384,24015403004543193405155310282774337,3723878399419406482655862363970,251480184924657299323393859,162184314905398927747515689559831189319,309522645737434884140308296,4209129124560900398920001328969,295005647150053973879330634,3793181271361012626553895589707,2416686261896018120991195830092,116241766221,295005647150034184015812431,23041728506159402222755220095014736,85080896313544063617944993504364599121,34831632655246777522003,2535573237251068064956504905556,696981373615926283982748220930853237167958,111949289303,276877368242553078756579163,156867484428278604078075700368811661151,1246944813012393125806699218289617168832358,454574557099129818909022057,374784271350003903954098027,287123632921345234632269049637967239022,658865096222756314780510634852445407811443,3723878399124258614864468776823,3783299521305122770042350180216,32470161148251430590330,454574999821002989960435580,29856974723800339718409370964760445,36602447773617727248255,37192743583977506772865,37192743713720954689412,3783299521304906568672933287813,3793203040733890052314860623750,696981374102783361978372380764608531011464,2179007819572186580172700784521,116241962891,101209577356,29938104371886057809117016161916819,696978714916565614411619260651752140183446,277154422952952319776017004200585205659,250569863037254002317940862994978314140,114096773021,3733767409819642805337719969695,2228558062879159615250573432737,696981374021574484519590694426090201552807,23909826915584906827689,302267467254038449236809643,4576057476125530029,29856974733472189105270564448540590,127895220419994674564521869248765150071068923041711,30507002266568192810809319411685297,33649779844097590302643,36601258895891119216565,26861378024972473800631,2337496789878408335131463260088,23909718829193849739194,2476109802223759500190170060731,1377629193944245332557366817854199935113153,166172485690399667443894345174160054212,2270441056083287990353557031297974744520649,34684040540910610683851,33059484033738884519885,20122527447360128641001240997894097,257528946796050265823352790,3773371812585659403318149388247,2476113429001218344082526771160,3654553752791684163433583876059,1361288325845743537990507529104133618472924,3793203041324257920268679124957,16772098722737419833344466591986353492928370654,23909772878986988361695,32321614270791040505825,18580549281233080221687848424904677,84416120145519755119347424106388559846,270826244791502937268197352,256314707179050564649097193,2179001774795568617424694122474,102820124651,696982703574187872805471228394173193689068,307104350097061633353291758,463037037836432223131965423,37191554706249824999409,102822352883,3793203037191682791817545258996,3763492480676610709047746140149,37486702611429177890807,470287197922664710911760377,459410703171527897864083451,162183666145628865762756640558666684413,30506011840789780320504635842140158,220046932590523715590821887]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10616010948297853470245859940083245264645461863981846967647481180847810896869105107724664478669740001035541395975421880797651158011627718713220531263757651309562275617042789232480629223486958715901415211498542828920068961981033810145591350538769699118065977307011770319706949423375445934217935132310803031853583654579864461070200070926778461892175214597691949681415801113863261822778832577904854339796992490466377385859799464586756530964499124106147025625215873644415893433197675723763993727818265289958787317015586449541604655646875294041762862873356486039501591862098692435660383880941650376704829827105708062769624174502027636941641422056283210384542574161179211063984252419726569950012807316121621855722705845844747844948571971837180487691777576686291055312219518755048901921429792372494380562309197446697870670648558528941321277366926785603845723222532687203097671773513699655450540214338876667093353722419205149659899005542255834090229366068065418274108578835031464247516465485913840810096390077811460350019372766093854629706826570863021198581460417342157678683174869178277174925357866323202206635040691615431298084719854503570664725276453084579568916756746657480525880668379316792710475882059226317530726825336102204134886398941275280926726617802442979795273738424604011110626326839242295679499110103680179982784872307532105225423412968096121425438553397578454268558379788557929240951120845102686345856632976448159200635066158997290216757753488276270808927182799700704610666255043133579612396817470271850364240925891957143062295330238490161176308366591829350560588283684508651606665912591615494942207542686030275868754299775771075704468845847725207388504329885093020228846583766186110421322457550494672628672841227606500278099505564484485453129928304530659101016167034201367284543499270752315357043023372795463514287886372068256852854181827320181767378253616640723728572531722302029299899488135763705368592855973962825274450612237111371931053477022915181850118759614154451837817660452053754178409058554614129305248669572988778125221430692980610600970963774840143095788827670541320610358810992981835709354461357840823372818982781791091271705547189742080503857869774155890017422730116174268081225476691755477973549251711574112947442247692859828576442230535691962165860595680364645355803026746232426532203557044066651785095234546996443777579672506268768317007577205764797156727681851725787387825597051972033872004144402997278834578861655574754249759736892001783211518655031458836320089612914194973761075468301376547550376575054771669030418260746402166734443400234987614893977969799873722625006333616175681177297768757739259460510533140516330302768276309376304781765032855205590300943415831461452501932968393661290606865651502861924024781758574906512053959555706341702196187111198858607859498683608653711118444708564221092801793251036994824588032066526700307340804336293803850060278096722180167421438321422582909525336385153842071152196205130795279294187191662367097109547538263073551082037102131248340978208103095857776718728678662226477429758823039041578838572427133162379573442147286260814370314962965911497500625911198136601351242383482734640744550302689386183218294299080405526007805701260030037522204184752263467978760825171464582853310556359053536322899042656519874177231715954592659093789670627147945462278440548865063111417226926288935617325208002983286038648815826241160)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [26861197825991664506880,22717170333583424789525594193958913,10304702164986902995967419068749827,680637185043761743939122031412482794526724,30506011840789780536690616122513413,304684728561435151883966470,81852210043895756799216648512280654733687512864780,33060384698677232179214,30507259758095331026126583596062735,3773396000105323967916474636304,276871759909884331276474387,30587141484040680792677271838562325,1911609144309572045044376442904,1911606726310358863196350617625,2416724951802412891149093476378,295010370093067964573194267,244598398151462392337370587051221882910,374785156793719442012575776,3783299521305122770040470345761,28558900523671824005096054224492578,468280382616925646485327670351186534471716,766340586849298832374057628984667946334737579344697382,6277862087470214374493200705068525064900691859714675873831,6277844125614377790491847002016455654856133855715509442600,6277862087470169745777552832309454932966024991771261966377,6277844125615046948980688109022860849847713420360308791338,1897368297227294833777361517197709012410925084528144657834139073660898588931692587,766340952224838821563929086286085229682217624681355308,766338393793966996246985541233633456578868238968461357,6277844125614377790494506025965013200083835993912430336046,766338393526407066490210412663704394823086743158822959,6277844125980154722137808293454727225354313308721705949232,6277844125980154640456082932815652739354337831302509140019,391706724409732243803740212,3763492480381408751883483224118,30108185147923100735543,32173968282603196323896,33945288098829181196345,33945288098829449795642,26861594246142497986619,34535439789602838222908,31584104822205959608381,29517817271173190391870,29517529023204852635711,29517817253581004347456,30108185121534821668929,30107896891158669957186,31584104822205691009091,33945288085635041663044,31436639013189729228869,340930363831959589909010502,442485446296811935570008135,360275538129070279925766216,324003335781555780356020297,355439244338615427194230858,355439244482743809409620043,423142632894712303955417164,423138205676134613663029325,285340291935918021595535438,308303831273901293110204495,233350725623694065024931920,2505817944724565500779637282897,2317670402008609009053446576210,406213243949297436000262227,253902021276796855387789396,1257898213499503969488221247573,3763491271455481050856539723862,3723878398533872686328894494807,3723878398533908730530352502872,8600633083084024328786146398640217,30911660032861337989466484223645786,35049271596843900279592537636477019,84415795567524424396280674722102876252,67796956609947007405797159546214553693,454574852247050402700892255,10385831787687244639828752843970662,493256788495342665231177831,493257378863210619048630376,4159626037183951283645597423721,4090253029095270880087980480619,4090301392622498481251604568173,4090301396164705704361229621359,4209143638755366494641562392689,115168221298,4248709354123799555275068381300,4248740792394188442878695839862,4248752881947676631531862562936,4129867110352403048884752455802,113023031419,4169524719433412293938318612605,116242487422,104432900223,104433424512,105505527937,475112864947218479671548035,475123491568991181428037765,106579531911,484794898125908214825687177,489630601404366731524511883,109798922380,109799905421,109800495246,766338393972394738565169457997412604542544890379671695,766338393972394738565169457997412604542544888232188048,766338393972394738565169457997412604542544884474091665,766338393972394738565169457997412604542555886301255826,766338393972394738565169457997412604542544879102040211,766338393972394738565169457997412604542544886621575316,766338393972394738565169457997412604542544887158446229,766338393972394738565169457997412604542573478487300246,766338393972394738565169457997412604542544879101909143,766338393972394738565169457997412604542544885010962584,766338393972394738565169457997412604542544879104268441,766338393972394738565169457997412604542544879102662810,6277844123422303789460400162302769261999641597410519685276,6277844123421857741889322325429846055150226316730651252893,6277862087469946651196001630372589022811649478646933526686,766338393972394738565169457997412604542544880984430752,6277856101159240143817648668079514216916400967946700626081,6277844123421857698325868199914804056412779950166422984866,30255578934535570725028,34682797512225863112869,11419331910365377149733988201533465312376690856,11419331910365377149733988201245204149899401387,32470161148247404026029,1257898213499720155471990954159,3723869934872273547237672065201,6277844108440127778408086326430224430392142883935812524213,24795342688717003561146,3733896767833694501869481629883,295012731618624756815861951,3723878398533530386369204689088,6277844115382483568629701516052583504880129938658901498051,3819512132756707527,2416735833167861145145346496712,231612340970128763888838075829798329532036685345036802635442250680219653937354,34240472021809630517453,1350389988104768387311612549246911767124174,3451281305533437990584366280718150104048282474187036825616453323987151,455783925712684010339965136,85080734133505068915752721102109677778,6277844125980333128102054994431429342846302109737804142804,37192960029468036307158,249913038346299138246847887147439757530,167502525477800362327216208234809530589,295011698492852656843921631,696981374102832883205835612903788915726563,302267467019820483630143717,2347406355559875410397355841766,696973397598874853089400212353379520747751,696973397598874853089400212283006481111272,4090307441384189657662554577129,256319134397610654163572970,3723878398533872701730917554411,2047287610133179675142859125244639843719408,2416739461273719753907621894387,696978715322273227600782983254887592302837,27156778182317086841079,30507259808878185001849201125791994,80271874299,2476164203885642158507327035644,6277844108440127778408086326410417389763576799537426471168,2476109802223759500195002423553,766338392143570285450205850400360610500671630596249859,3723878398533314149815147075844,2773168248785530329362929948933,4090308651047897102415178963207,2337458099824385558176601315592,277154422952952319775800802829289527564,3733781919438559667073521162509,34978161647371867461902,295012731564508993519982863,2456291877425353621063954340112,2179001772729533281170834888977,22068053988433240810523809204869394,411048357058066173695498517,162185045507957588559716681241761814807,273243506459275586067208472,3486308759976618446889656785177,257527913490109977001728283,2535573240645593299669373327645,51428099059072588524860560123114136483962517938738671488899361,101211871522,309522645611320888891644203,85080734133502651064185549435918653764,75729799970727545523862041316817633639645209935001110085572956,85080409565402373451361176314947869030,2535573237251068093545686407527,2535573237251068093547833760104,2535573237251068093545686014313,2047364697973484414159784232609026472024427,3723869935315049452601081600364,25151386309447765522154606459918702,2228539928253725423486414494063,28485214011174031923569,85080896402689045958799755536240187763,3763492480676610673863373527412,28883300214535773545715035251448181,28883389355890008650011861386041718,3138925056328096010508479538786997569817624661859282131343,10170294133399294109311005329425288599973435793,25232347580763326756366459656608146,25151356591633120091309052928170387,24015403004543045831202720606362004,295009337021220287104063894,421298987148562827751034526650339092435211503602718614833744877975,51428246220553803100451117208032603262826068108504196271610265,3723878398533656513547049146778,291384330143556117121472925,2535534551182082505855598107038,24015571418791378763220315990956448,2535534551182082510253644618145,2416745504574418062178744146338,304682365432396758633716131,696982703574168056086056452962746747984293,307092543226093552830650792,2476148492572930182322506865065,29856974723800044570495395517995434,244588337076039802588686110220977740203,299846662153940440689711532,392916535835196397548018093,549962108708018707482251286044621739858350,34535493832798366833071,766338394106286333340722921265058457760297604460616113,37783490024808610929075,10304672454428764718536550725425588,309522350535433726526888373,305890702469599640033040822,2535534551182082530049686673847,2337458098201018016701543389624,84415876746691321939933853713387919802,2228553227175809090344280791484,19148892559436573398894741836929469,357857391305911442713319871,4040787420632753455921579235777,766338393972318508003819532862921382881661098248411586,3733781917667456045622029195715,287759176754980183470414277,6277844123056972959832688851423150788175590605098596211143,4107742508908419528,51428099047101795059464358162950059085575705596176009124157897,5397395639021407137048467986849182812005931467,85080896432399607344587011642351163854,275661947511497510402857423,309522645611320900167080400,696982703249649489134464017534816590240209,2357267558304590876233799244244,2238421686427551918456736684501,29856974723800044570495395249560022,295010370201160965587343831,20365995605281247586097345128962524,307094757591989314265684446,164844069486232948137899918192171686368,421298987099522969712530635803767957884085749307797408825689905634,421298987099555896248338101761990468672602207034089155577112992227,256315593253331624262572517,35126023839124121131496,25962752021863400093072131648690665,20447154954256206821151155791469036,696981374102832883206426034821534257519085,309522645683378491520424430,3783299521305176813237878626799,28042438110221288937969,696978715159984189434856885181354175928820,20284756967689808503898857316719093,421298987491937620472407632525128708298034730078854784464155351542,168822178809387606603971444087015479800,14929656121781454110424799922887163,4248723863004630468084084709884,766338393526407063830050649168354673577207503118703101,3733781917667420008022474758655]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 782085078633803793805141380267927098209026110877711689866285382943615797369985357652219507212112235424109274305541288675370988709132417411010321908559511793588857982095606668395038819769160360389237129041126654978391956434900392609965846403254948707068327709324383654732203766021775868331592275099224883880393860593582340739863381250042667539898593202327375910022098858383626369713569551408256993011278461269619810358148344435724076726940731870689329615341271239045898826005421403712185471054286336348076777132625454763316829792049241372299195848495508424555023866676679933967861783049144564336024912230669200853591442794338061744084608963870101061719938990076868202355059264786866143119066223245183373174133498181152860654390565412611897666403650021918560713787868745367653231564803002339310373457965903362771136317063057714271158441335237679932357703111301148428806219698503917487011868728463177171896255485670320460086387875207917993747987529733677447206888609749217728614481347211274208395027257093067649664946252557863855327961810769355813186602687869859155071233772311660321331962632382519296511833350405760285414132124595884109463980745152609822063315209261730028283691962274726205169047104992168012885205294837212545670767265254813808395554248532061599192899367179767170079125683040829808139986684819618450120088269318344684889891696486170660837752960337530553515416014124926680230232893484855409108865106417407642888071404552310157605520950637135089957375739412775022583069545067629963989218658889329387760594328512010499880110938565351583487619977411956813960945355389266073692190393785769143060816590224090122396903290983068376884273467129278651132621666908171490278021396972058902576601290247970078807521276142874313431180113843162139277656744061944545775514453313458873061907471987275648403822953505059064345969203718034474551328564785468336134920706033565423887819846289264632701374044930647017791594919728145766464017647523064583805067834850988049879094985281386333514641290260784320791209668067211157144237721487278530462412142934661586610953786619774418202858516166559469232572698411519424648802059846128565068858038878008627103034935063920364676665835992111450423441061738665425137375669950504965200722628683245635691220013362548593049371731600611753045752609435717405960419896425391462829066809079425489017261752373978883442010732780563917244468833338610957466965424002348995984337623259027933401215241516809552655530090801008809422850537555203826346488273680420555227911138629984990376440969610912636361101192122451793166485613149646690622819755769676330054187384817777741117523488312520891311610267459756888981789102451257212550859038472095558363105301176354587149687073146515124591034227899190960728315636500797863407136035364170151519248795779428496292081663495655893189226588868004884953570840876936421765972545471800724352746407716512844776850872931412553389144162277489791551366296765999987660863943329072602306702942960145838507288240699596724654480357163525419150358295247074136435037935370150990799463351366352787421185215281100346122973181399396957581226639555789228258571721673331193187005998519996843580759297661731439365496601158957386921766539128584685075158112365348673770792934925659417087906931312303799851174049532521934854365093781221388935914519276629416355950029276789035426185566333114787265030076650941144670131507286398284227851281570432385171920917995336418647284708670476878493545323359164065997342456099071180194541269966479345789283332594568630410334885383409776716254836819428202843512544986149734961723562008825882059972292553557991153300874003643941113557345505991671682745714987229403575199946664479688156761226451913543651869526716290316554752480249976857922244874981442716941466622833341369335033449152314183958122383916743162624662827500530276917184008427425441779272197203120031749826080295947867593545119891599473536668622840589813328137054149702163750936343031842504)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2476152119645536931389383809536,3763492480381156550297638574593,3783299521305176784648696470018,2337464144601255746696218024451,93547479519627665631570852119914181956107442362890,30587141469531504705757496295856651,2357271185524969736273956117004,51428246220554899405112307538593549046946783671277384554289681,79734544914,31289281261958731012627,2476177510334664067738701994516,2535592586705766442870347635221,2535573237251068093547833891350,51428246220550514498765125178646775060517859295382866903996953,30992789678531565876414268742539802,2079921482276397535725963962853708348004892,29856974740725743986936139279145501,2357324384901914691888170342943,2535534551182082510254449924640,2228539928991865430999741110817,34481304692310739782954165007096355,30506001937269466199600823354563108,28883300220580402643788181124979237,309522350427382521721100838,36602375944750834129449,220049884916230249637976619,10304702164990592849198520632842801,6277859095045968778615238524823031575191194684774784997939,454574999820996384031808053,3892234614885201898028365322807,167500902667128020416826783050263829050,4143813095423580731,461828407020607583086942780,273244834714925284021344829,2080011867345974132072969990744461946952255,308303831273907890179971648,80427868191265314913304215336900893253,51428098936341526760719043185142803256298045589525249410341446,231612340970128762281728383086015134355545494209231777569503057427429640936007,84415795567535305761764876140239886922,304682366206947704148236876,304682365954746121257392718,3763488853161210035830299433552,555407955725550533873889756378362844355154,85080571794990405781694210867874372183,3070244848864273304883368335960,10304672454430092956116870290119257,2535592580064145890017490770522,10323273131373531958878941419881065943535282471914682128993,94767127142,222466703393909317098969704,20365421138231644363140675460995690,5620305079047159135321445132250311042361596526,6277844121594980591769219822906408930291893540607128803956,6277862087470214374493197703222384913218346481763128744565,23204334450932379557535878146890359,766339856232420741754250898956922161907176077935549049,23909772878988867476090,2535609513438380730910772796027,696982703330798934589699265315005591984764,276870726549892051369925246,374785156793719442013100672,257528946742000473762339458,274454203490631046900324996,6277844123422170001315451431134047618506238044890303765126,93547301113643477995589066600286380826177339693704,6277844112459480293967895679645233184031781385658091215497,51428098936341526760719043186441026034618570420633151825549963,309522350535433719815772812,24339485793635942417321298967960205,24339485792427016597706669793254030,308304569161698432016259728,3525804365175551058874964515475,421298987540881686212702074390075931385694283305252232646664690329,10142413177601617588666006243121821,34535439789602838321822,2822633862414487352197232597664,20284568800803837126079475362962083,6277844125615046927178025502502676606418528459845552085708,30506011840789780536712614946052813,6277844125615046948982681951016538223657069130950729308878,51428270740478801951601675631635432531902097758192118797867731,51428270740484284010016582477911908478275991395231212081027804,36602447894566155885279,658843159579349969531205120253056537893603,577178715886279451109385750502753301633765,270830820106540948193811175,3773352469772257303688146197224,19797493857452180447155474391046892,421300193038654023570863944287344516954930570007877522182629038977,1393961417436008766705761641601685162564482,696982703330749374669967986717291393096581,276872497851704879334333318,696981374102832885625458337764288428252039,276871169560019785146932120,2582562668791637769123268145421230018969622918966339890696292298957789618466744673417135833532154474060844579911181442047]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 96339569999330582729990276948532255750833496843943581633835587574007476139343349460187562177852656102171994734473732248148907694919058577958744506539110053716527093677995518022006682062580148275321772974029253900107452825539373552488268832950796394112241779967354228864274060746458499860196809897269506961641257298225727099850902940942491472399100030808805345674767028384257225129975422608004309008716768245902606105517331614087290841280548189975451117692236558224502173298500420121628736351994627863631334448253701143651665779595810880685805699767602886550103581365790652039586033690360090047238455276590886534609790344316863133985257733096912345123998837989955848297620662428233774486058012143206020312437486820114617875490558819867568550341411091971061544290508914349582487779634381979589202302018998641323695228463203663427862742219804587284747715771691793303971436799800331118723760153499257970520778372071929811246509417181336246404957718800792783777369980082207639890006338690929015369315469078548775297004087899408386653388432070811567159437401603390113918039789208931403139939392397835020954334778991095922363555318271707550534235886025800523057101596729660037778400493711870542136902929789441954825564278574004673261854124206849083384084471565880101472601436126437725924081175372161618229526371390748185032807182568196134678210283227795767446311141992716339062146980702666623207849805617720109944687667143648390567372374346645570735128603261941339191092955709492514851448022047111746798483206533999746638745657697950841835246751451991739421845061087153728851992335802524647050403882972430538302036629888556072454557417836506471095512137586070404369071457455327707848311028859217849187254591531089079805522870160113662034840552582992727638298828629688644139532521986116375967835982738634483921506868839935924806001462413465847974527469552003167204682742216263756260115901323387533840384921267969638357077425434168200593146964017701986669902185866842152187393425473367253024941792601607678357631548366293075744302468959762580308318172308060703728131578641262092870626461912525713622962029460660462959217171263867228018151710786697187956186162337310890071770046794201926413256774740262200874826206048812895088308239050501509057659315194438464052195814853249667853456560814841296386254014751480652189457545920939833509109649943921871558424528716573502623813499685310794159518565860514703825497352335495152841884611845693002164948972408534217183480703189419555264265410626424422321287739260633600625634557147881892456275277437972249936043375136750858759131180143678578526409706901170659809664872011570338804825874737002391619877627104038381913608520075336904870155868781806474978602627527694689788012738956721947258963243816879946711995291024255535787966663085598521052587372715643666573223952848570789094272215394078627136391895201807053736599192805709408430873742770284952017031421251949453405358041483924980028374316059036507715112170323967863985475775597764277607300288818238737764650240011348066087387848112021733254911608771211282317042397943457707537174023927811293091491843250205106307655193528129840806)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080896402679367025142574303210150985,454574557099165003281636544,631635859755516942799583184777927449517292,22716853402798152146275088674102725,4462595629039074310625894534258124,2535592586410672580881959722445,20771713137714582828477245588118991,6277859095045968778587988945251339161672122949174174457298,766338392143570285450205850390687137854381743270600150,6277844108440127778408086326311377350474746065662917516760,305885979526585640750292441,10304702164991035805212681543065056,6277844108440127778408086326311377350622320013849444359649,295005647150023188899536355,2416735833167915194939288624612,2535609513438380717724418383333,411063852395152285389954535,2327600518691283885289903332840,2476167837747515523384649162217,297428369414349415783276011,3070244839271966386558696988140,23041778062448813709110373809429997,23041728506159402168703226862935535,479958309151519384916860400,577170737840917731581893421520862388100594,51428221700626245729296527417512466963152230004115083500068340,51428246235524695836161196505319355035631457920068340143398390,8600751901146032489903186796158456,2535607094700991528149591105017,5709671412662073875523514545575574218505494012,91545705981,302267762492004611255803390,2337458099824475636768634412543]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 35598346944757997549218012324997957163340739378962422569896311499641425550131533097059476638626225830771464954781757758811355777389790759060220839549731733089436131122035575489487008028862727850424927246219590187113148377644088162104952821072064400465407656286068961751951328184537055292114144753556493221257825779158036654603454966256945559230211312769813176679023034531178190011049230990037889250467704234857563091399726020992084245994534639221336096934992546979802356205449134035332820107135652996403136682930553884381215596788104025251736052697703544421278746194107460981180649270100744579330950263388347120573875962917208769425451292549420163297919623182331498618833982096305706085002392577801699942680936608828875410160838693558747660715217564797893568836886212699192848966272096340419722912437819789290273295715970362649777768021065447398432594842022953982729970321141584576561295929799970872047379298231299931485427587474224746791208450919018520904699183542467195722433836540046127634067548835001109742655732572734715784449639516228998438551170487092673171376486247914349182113251425357878445228749634993756091570653126766169746705832028569426591405155618811795922333737434584632034715536693726862503270786155896572741001034615687745183402247980992977008942378163144643717526117616674891184136502059299184579351329797626994002304691542562044535664061602547162627120036309888228895875015305867342048426869617486542220534678801441715127457346829489678333540164737484790829045798713974424189240203721209224078640763429647816173308493353430677592246474950535559375081964424888236455462730149843677496854667304237841323709549181938226114995765014531773544543014024193000830046791887419520670960606488947190978390436463713303414535018227385229528752195012922834960274517224097581090537065336826562292505946207880526923861514307476736325142802945865003452555069687121826103412665127558194402364583458493605278330767165481404270158126659003429177551594176650614169446489825083933288106828743111663188339676059073146376155950735196859863669340851994832663166536980634868742505703031114056410270213124146650803452151439575785805255967212652354920184181979671235733768627450406163899551798960316370997522471414068521246987367914084228410151138009233745307342084145769784323417067714611855171011973601635423615426396728082653148616348614992760458641421618842943159767171091422498001371844201148394073483393202660586169093883790918107674708793664222826460154968402633127303724845618993808360120002357056198101196243524706607318540499226045831491470126702958491617738562019115145281284076259561764323099410453195826829966957416625810095153059185059424996290937486071974154326026241176188260514407267662543227372123289051811728897289678340985446416587126352748603339822350597634869980065070364300062217675004455998974774980091824066474007457214962188362180456891447728085003532338970060358672058068430657030772)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [305893063778893483495562753,6277862087470169745779546674303132306775380702361682484738,26714002272539253153284,17363565088512509717354553282829830,1272149491666300458289085926913464087531104615779212811,85080896432393562272676988942349213199,3070166259093691409269766528528,30830500685096632955841576960925201,295005647204103770776641042,295010370201167567222087187,166172485720110228386743467371007909398,51428099011172237513736649878389643296395710365201599070510616,10304702164990297935546492332056092,284125314881608709078588957,24014927624686742370886763183382047,421298987148562827020239079271236360975673963708428155445451464225,257528356446190115056557602,85080896432399606901774991719746805286,227304768017763046341254696,3723878398533872664338930376234,309522350427347328759078443,34805427028982903952681496392343084,37783490022612004642351,67797524626382444011397843746247810609,3367337155682124784364033809971,264782501767774641478082101,2268154009510857614275298369079,3070196483124643542324197760570,3733702120150655256409590668935,680645161303885141155063788009755138367113,2416692307115412004494700584604,34978125583382422363805,4129908220029492986305797824163,307088411101201899805122212,766340586849233481542149431461078466896355064337178280,30507259758094297918360070739730089,3451281307542723642908077300176647675587521188310006916674739963993770,3723878398533602450560311926443,256315298033368850871623341,256319135028193776497270447,33059375901157869919921,33060384775652712029876,30831481242416236046875731857120949,252571494337873805696006006368588177078,226094366260204621716725432,1260165177169609706096111527340017896493736958324055738,138849614075919092399696508278639774383776794353346,3644650234838800546445638770372,58491062406781639478676247560183127751,30505982130228099259251362005556936,766340952224806170407440625612583220565626288134987465,3451284599355675127335937475623675249108101171644453057085948177194702,6277844123422170001315451431134047618506472234281764167376,243021246520722781740605138,2047364698541441415172483304642159219187412,4090301392622498481252409876185,30506011840789780536712614140747483,2228525421439308221874971385629,475123491568997776618757980,3208861485036234814373688155998,34156845574283226997105035301396322,10385831803404314033131170755813227,8337122987065711436386981301919025555720156362678714113903,51428197072927920811101449753712600726970394987050999626899318,10304702158946406833337084407160702,90621710642189824643987202979772512786781262290817,1911609144309572031850236911491,2535534550886916610471823449990,3451281297297488176938185562211297452901395426754150181938803176513436,85080734004727865674042408792043954077,28272950397858112460230108863418461282214121615429610914497133587062202288,231611567839678941600470006291238442733126568337478415628450822975593456771071]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 21881326227836505218479332297662284157579511947897232361638142004086487166515932132600517302697698047709052043455321939023798860468004270595311878955610157078422137322050646135474668422341452488058732876940060205034097112895076589815210830274514134446848422000255916492482858787097722374595035117762396402475800007890169056166082581397653213513749734702993753950117834483237040889943480629512247188064976565040996797918771452821749427291065422382648218166286218999390191699919587587289325458721083027927369673199056919214986995915564380471243252710255429283620328456195710896343549355975228089865486311793313365047667338712082415514731135145528517174918440474328145553558623506151010945093874995124943415760356437283865384300942683956718997696917644375968697340406803804857956751307306693477420333069121226774133579781105262899321857015220074843611008154823807531792571998437089610858179977190415719901676517602388971465047038921176104421398951380908704753328703587071930287779302887587649820853460142859298603567778726032811726187088821227647567337129115338448741365061593065133786001171012658300068486037050338436208232282697690218800543933910391140171283108439792610201935503058483867729480147381598408353829085679467225085143937446993258319378831057322060507594457389023262525216103735084799578533796440640365404388604716679312813577830884734672910229801537875553644755302494352662633865313016979844243352623921648347926664813415444670879502894747901510024509492077933463798540141910218321778402572005805737272136965720274120070482448911477306813030986143090562008396641579431075778911477644864990834739380007489599142709671056427326603907266155129687364943602023195573185635810887198998768842720579970960597130604659485633263819629757646337996403465160158299131790792928710730890052227330263947747765529280815490685447459220146974662011257774200572888970685693964943233984838447561627263333963345598496601308563996538141272752294347995023078163562781214576612708862123623032436321107015800000350993325021288650442027285830229989149564658460966973263902874888821156401822624275832610847760958648487255108753376266398438186864408090571486483308366423177003483177352968645168198295120791964374742016662315863630909038737904679231436010071623489539477835362007360049699435337999614772519868564420300239444675213987384160344605788522826373509740130469365315841912617929981405210110830965001266995872478556718116872662342176899962048873792368224199715998781135834267760602000805758080756322689082374637600549323680430616861794762799773652883736720302167367206882906083383970605775037476613570786214009599781553854294558366554545087304830020026209010696257445154714159561363290144999943546797111462264047191088465920620075616777559411353118080286643370031478285291623987374792931833888824627209087836510270491812427868543718357991306931943753925539815014089390238887403303747976067276667829206390273058465387819935224298298400733058775424276090876010435533690773801841490495233424159119271284430062018705057654468454952438575738864537270)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421299791304283645894175447787011723302616626050814225469478313996,421299791304283645894175447787011723302616626050814225471359197462,249922448552426884191353136115234939162,22717170333585490806856248589951259,85080734133492976262689068722957361440,2535534551182082523452885213474,28272411108421014433955325807809446685583593575912757270435462529325769115,124241020251881724878482384709882280823702773997989,2047259691801443902554725170929776697581990,128285755758018716496214826424032174505,34805813319476309814635624502436267,18422642422887907525353042741420968903662772654,1225144806671195911933307814421930605158839,196735561181581219042491285537764319673,30830530399283615249872346241737147,13381906321692208969381112104743418109030965692,276871759855834540557345213,203427547022377903554072089787961193320857054721881059254264058975297018410235819717337562,719079023201409917635656978817446152382210403796346605403203413235261105673816303622113764897853311815381671240379978821894648226694684136360521876413686271]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3967127791871318821876898440058948571521153001065092158302779881483802942335739039074597691718869938472612573542089345769357023423940192149862783566604899947681004400074917943314320601139201446640376344686949484201378299889750710617140112007929953967600923210990610068452824222053849999937450376429572841571144794383391013352757460188560859893417371605426452265332495907298993041499937444496754519088117971534390617426676950261419478765009892762280786006237908698456226586004019206405073239206457238509015372017418381120109351010801526115101337041892166730322546346672937803056377632634469018065627501533669107689688095234124288253372848324476643820992604934977227246606667517399301120633016866701510881541906352626636666424387939325132975866814128235871633111554118071572643904416674279839583071709891682003561601945059342467992722183998293395675366055355502668406843365109369691320727371234009816554759731858157270855456561673012385798411550330769319630411375986106662233137381935695976425511718411356126126359685346936894227944147458299889017184224861354726629984997685534132032448941072082374824371951444162616686280103438189485979444609479477283285247096305606186920166510014276302475310187079517423246233602235273559227378335931524170939351771522266347927020568554647141658740567502273805026496644599770919911211072819335074378424912126681776122107005857762438676181417394786781277041397350345174722055473870075538313867465658356977010340414202619095642588635884348586410489595509102072918498624193314695935980516849116381768146588532592577988056786725260334665346194470449544103926246182559199902114749274884540591515556404556178929972075328265341451399940652027575560791123699503979690997114944708398456112843271259673362538108119018978879567850851992045120005921061059053864717122082980183709678012249679826865911396413347156807624276383540449768119272201955252744954625712966655820119139328270830914009467734375179081197739473609739180418438051175944302608810596645365745467880548534210634358756533713812933232169150264404218843551107743255895005692523921944302752322495089462541900857267500491465578526053861015091843861001299777568759086649118746394954221100970354923558624631751973132104357905108759382917224457863769425598987089841614877991141068030201957924632998747797187621202200337682062797594442621715919092898276021077064817578996465528275634325765219935970758239089676178416319074267330706053507176113266281689763933550561099872662779608028216249337497748596634729050612026404289664708230310544733714988961370847655150858366620948631625610813574530826534655585882730053052727972297041213500940816637942964092739012284634222691732400186393434641470287765102988998156502070146232060555491059526281071137615301635810185799858135899387535643806623547007556241808845839633109001799839193539721683406269)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [276872497851718074279174956,253907698650631610280138872415893889939,421299791304283645894175447787011723302616626050814225469478347716,206045836811195672369915524946076672966,28272950397867553809736378517677670705520930001778107486643152155034526709,45676966728517853613367834981589959133023294530551,343771901384996478290086586239184143300604941476049728224656038782003189195771,9317947077464958320535575336195963904249098704142637081599]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 233125033089378536057991402020775654351124823431563861500128065604643797483611452503084302981110721147553172670337525317619323719865525083903953283076381106858608920777438847297065568351362575103666903650240288174707371358105439234300038458807383837729530020900661963912540640887680788038375342375744836721112602358377261105844024607988556842726807086206908793010713874302425811597548443343879350907190989767607955997327246620237392335456964242579244393866279398947753460822526923521997397316468701338871590361719775612987353772830174886637921357521295284790273879461036830891726146610700741231572386810197078879328948602750717168123137983062966255807552859511272571935650007322942325482193014953414726193501614833600036594994999606728482929643555328984514513048320510842164106636163659448498325976982232640439826948503116223099862287996040722454779987517753844698676559312662507022219995203285638738923511140446748973407838612408651117021621575943570525951499042472206969097905590063497418843008384465288327299790376626417796830659338781078699734461278464795504900986024863276110644117466460038344557319962622982859045779630337081909524493276714463486619883959047507233231317603493467480047642086368938722418132469994649930958622198391456450964884747180863916388798336779622244044621800855808743285627183051692961053008821866698933608305128631549240677592845400675650197560159649168494707043464392797654253053010083993012393093066108980952296444480242167085842108315459050391921974098202733941207599960940000641800606728193122461119386511957944685264699902987049687377406422237752112739301137871373110097117913571207727453070043356484241688048555435620228409023690274134692266288083996122527575511453986422874369065748541119989694080497392064663216952717807541973792783095130960070684874430685427921646815076539990103583007537489081975914896387359007821290015762236495869674081753575970756674031831214125438559513034201813127853676847184312832033097647115517672248718710360823933224676135368059033634330404375157808426104098651180732336258079039397615355658021485077008203973713626788428912690300652965148136136341537414256519874994728134192919889957715516656600969217573136136040659547881344477806528624829865373131780560048267014433359840085783178334444661086239361203451682137712486905360255445644417152825278845755434640952421838624782921263453980348717794874835482574798608535329859037736438233523968759830048754318461481814419182683004877058031071150620916305674923475107945793879674836691101284206919089731391357319472705638988842490259361820190452029987697532060651129282935948449267189701461301018366394991871259180876745080156946487879111532076219586720757768712150884359653125540825575616704866526218683412126694419048935946651203472150728587698399852374649877748172616909464)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421298987369323001926386599859883243795657488807534602876840617172,6277844108440127778408086326410417389763774995304426120406,51428098936341526760719043185954139256944844761606444992046333,33797822254624552363263,276871759909884328860099840,276871759909884331276018945,6277844121593865527286039080687447365108803447941301150980,295005647150023189973280012,421299791304283645894175447787011723302616626050742082098769044812,162184396411408589521477366148541588814,273244834714931881091114319,362693684952237913229600086,299840317068524611945899351,307093871986212386994333017,227305210955804590183982426,227305210955804592599901531,247857539806734889492555101,555392667169343382335576779598782557103455,3882326258719940343936451814753,227305210955813388692923747,19148456740462739556785849406530918,3981529557882283369,5709682301696517132684382637595283649372759407,37192960029470452229489,35422018535405181609331,309522350157142350796531060,307104350637504599325025654,307104349916928658944435575,93547301113643477995589066600286380826172776293752,33649959941898096780665,766338392143570285450205850379806805441852070005712252,35126834603619243173245,6277859094314727261877017507020564814837918670875797103998,31436639006588096062849,309522349994931395518702978,33208084958790971991429,6277844108440127778408086326311377349146490420363282392454,47815762257045511873927,276876482798848542256014728,454574999820961199659197833,287752830210208947914614154,93547390316644210538018406481253028551920411256206,20771713103856247263142335768077711,2535573237251032031761439434129,411053227052551430178743700,2931588307957733810748174935445,3525804362961725590651708679574,2486073775323033812326495167895,4209143639198070324804252411288,6277862087470080493779482523254438602955693309110785713561,3525793483957514632296224040346,51428099032133824970168024809054266726127810249685608873633179,3723877189607999037300553328028,1911606726310196707220949706145,51428099088994276698332569796208766883271005606543603523200418,3367348035571725408464978879907,1049896472307865294177635116452,3783298311641415384663353435557,3723878398533908750318340187558,3723874771756359772857562867111,3763488853161210071018967541160,19797890003100454939208970683393449,10142403270453049909069244167628202,10385831803404904617226887637542315,10304702164991478743359784409114028,20608176124192823071773857920722349,10304672454430092956103678298138030,51428099017158548220244028231352045318389314640171136733193647,10304702164991035931339861804754352,10142403264400598490692155161224626,85080409535713575534448336886492702131,83086567492511346599498405828904494516,85080896432395979681468193672747460021,166172891338591740477356867314714224054,85080409565416877166995646704291882423,85080409565427757499354152972433270200,253907698650631607918955630976775792057,80425190378337409663526048580602996154,57163132643667681455728475384666269115,70456386216586847059251190246918006204,77102688553871819059429653044181706177,225987908146235002309253588375153845698,252580904514281318110729845164036498883,2052663664323876836022251746954880496641476,1023691663359497750948041213714282748487109,5709606065818255174862397303896967981438641609,1017711554404873293105251045721857102048736365873604042,9244375313765968602896380110397918853172734368122965009867,23041728506159402204740819974923724,305886274800611405442393550,2535528505372266596842797213140,276871612173769171545466325,6277859094315039276288543991684903317644158203362723833304,19797493857452180447151076344538588,766340221473726145500904656587437026210486410196887006,3451291181373806335426587438999155669725705024653722691249657427305952,101210039777,6277859095045968778587989107520525555976621596653292922339,6277859094314727218304258785535028404990163669299393766884,2505820363166608626792581735909,1272149491666300458289086006147671821189325713902347750,461847149182795861154801128,85080734133499024582000645545273894378,696982703574088819461061451322748981093867,10142403264408420504685349713520112,3070244840157428127491186435569,220049293773888312896595442,766340221607830074479980449878130340977930996482090484,430393531643407235837732342,19797890041790804217986280237180409,3733781915305984529824146793978,51428099059071857774041894671655034625829828976312489319376380,2337464144601003531920529040893,309522350085058363916133887]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 182091201511603898282124272681606560419560111430907520176199513094667444888837863728810937420862865187508057195226968555294509352680820200294360773447484964622635346863252624444148557679894519447933518592533018676048030345880834979491063613042943819105508116271155887908234372218927356877951562116624921484237563920573365409064659744563676776602688537867202006599346571548221926435151169517017710448960095319207332809175689626820116492702758204594076591018398201533011730141449006133619984984053776444128569126419449732794124857068021226276392841509148961888069464387134603115074169294901671504291488800213314412767212993844777391439365329255329518285888554492197309035595897064752137345719923592319830936204446371993220085459228020121979523031451189039895924595663605945694525763823999906522249731289181308300071886474313701122092038747398663334740013711955755879658029998007231412005102229164187726040360371621099150344650329738314285638155753965488243932465711897930193288072007856277719407995386435829607115071606326246919778457806042222045516082215669363105061463446951058033137088426998736056634670485020512832662333704243152688271273336826762378087365215664415676287398847912981433743579744705549498895542246723708124329809542133462081760175251584008930024427724350954667558873333463293615286118460830964699952413531930619639620353756236271689524056778068143252961748535275154563440772231977830841708859411946206286343243644523554262680141767485838228277378986015016116257178952769090358857328257513390684245566168155396357418189656431100339923190450525469938246931187416185386130516850126920924955058481724156359730656192822475452005064732307607745558181774610424019356653092584772721171179387006955068438273922364350643533196516059319238814683012147999985249092466094392638453276047601767157535035248785369942542252007162129956472481628344989559055603521598219176494253465315485139294321040753774875477935128488901463598986324232767437094943585720287205901026077025555556598908286619429242715521775720282706036489120591265376943126124709501930949978607890843241064995120873250206254255986852752129862084035997442743405462896733238050419794224005527327222606493367860662828855951362965173738386220702668743227845067265155488156980435760640965159825278370221661609294545930326209397259876453098177084112319649280332591591832314658898429252867237319124191440766771236154564162622435310806567583785175324929256126462429023929514110191305518525460656214527884222292415941236844594914051797132409569129483763650189940666665727861488102127002242991711993961086185051152948824067071588606963056805834733761864737121042259581200291937136862604347404291200068323949188026365077281189981531537342319609455457186899486030018930082119498143642251987047324272001581088636715739423047527022087525394433010102190459764253642600936413602101183039601188283543510017226920968797983676373258753572263694505537164204584627348765613766495747073064674794713508685398174206802525598806791207424165309179587428276704112311467151016319997151108079051041925862414848009917150297695236071193999317223074333144664168545904049482947676726408547602559174512480781509802810047762571900622852562319123880182000118663234220)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1065605694123323202886403400936096342299163153603372547,20527977554524046504172320866477576,3080127808732633588212000040458,691528875508913310793031386910261880497677,14929656121781454110374215408592399,6277844115747858977962427245603516802907908860388845168145,51428221700625149246229383474480168857879130460882015998060051,10385851611655196043942966307628564,3783299521305050719057461847574,37783489987422799668761,2505823989943959364494886544923,6277859094314593413833067601796179190680491750333875791389,299849025319003227543578142,3451281306739131955278221879275254566863769705267421008951881131140641,2535609505025620475031505643044,3763488851832612035582506214950,309522645611292308568745511,309522350535486500937541161,309522350535400734466942506,3763492480381246611295070234155,3763488851832612105955277448748,227304768017760847318001197,24339485790008722218605243905123886,24502408684908899866776931010029104,2535609513880958484486842885681,3733781917667456036819493725746,309522350283243135798519347,305885979580635433348998708,295005647258153567937766965,309522645737434879845344822,15254194488524990819308924599707193,37488251812312496776763,307100217071619417765324350,6277844123421233217567289613213051970337563240926992180800,93547390316616960958446714067733992818728272176709,51428098936341526760719043185873009618529942931974690308957766,696978715322273227605948756215245447374408,32322569069099636368969,249913038346299138246847882733287089738,51428098936341526760719043185873009618530238187966260718675531,275666374730075200696231500,6277859094314147246479273457584297328756212707736293353037,3080120554292272171703679067726,1911606726310106615428599457359,2535609513438380717723344643664,473913974660849086315439697,3793203037191682791815397779033,25151445730569651220407800007075418,3080149578991026780494838081172,2476113429001218344082526873237,274510732585297806310147881850239231638,30587141486457203185341765692728984,766340221473916705620222375801932325989061754715514561,2535573237251068093547028457154,257529684737870812538513091,2535534550886916610472092870340,70525706262482337146513152532459369715918050797259,2416692307115520097479606183718,84416120135606562955371264941518268201,766338392143570285450205850393104989529591405361866688,3733702116608448002508540291009,276871759909884336914474946,17930907987841576446997820469454787,766338392143570285450205850379806805315713897041602500,2416716485631804297076852041669,2030448969196167534465169663943,16633437962909297283839195769579466,5030592245339742563015217618724849,233350430349677100989065204,421298986486509787223810401780001409568578842546664273076128425977,2505823989944067470680105854970,1377591307051776339940630936901498664495100,90618766519094057657554792764849548649634053072895]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4996799187385620032659708463527855960063725059735942114042049904510185559922288237949813781842680665262545828552275051242722114583047927578578030430047522555355879954384509700328324921113439048938512131930450666972933166884930287855244990033814662971541187613313368418414581959943575052971723935074452699763224244963813391363399259036887990435923770421064308633006237920337000040621340387343861744264524921932376881394287747331208825406977960564711715807352302401341629919930814256659139701152944922611865879619973284953263922094493397909649747854564386162142945307289203573254623697864244661972243716070854947446148935354410591035394195956590276742839225220505174668225543247840895979629388146874160810860922640595677844082231588970681367291228488305486509822984107240559923980032861059043593177322229951926986566111566342337175837618631477173789457259840369264171122129389618978716309542487758423211104252841795000400489875440841148576972108696329203820530280836737229364474720523238595486936654583277276008057880183764139517213081932905912408420751662023010774599236176152152194333969007296325628793974357226664011386143167336266533055233449278084406772502861716642011813235320039860135610764935822734401049259536724637803061507447857845206506683941435941382546698334609866447816880185352903516453600009424172016781341495195748393121418219152940520936690786889542026959446811741515242491981787777983265641044810513347283638736939644705982750047509322267199240596381464875350546766310342661976702385958568258437889206769653492543489830951436578708066303309394649825487488647778309049575028090196633968902838130860051012448170780393950293835614676738729217475495647880615774156537171964474210263744967016374239249480190224273554069785766053545498501220724894836192230684464840142114758574167185160921884634099444392096403131937509151624691395871179541758044944138263713465283080905197510026501852232827827838812633430661638704561367289868805679099442036441803445280311950919860164797577123284678049457160632898708379799774450827159800106402268410690651774738190389349645482176475354888056309675825107951226425461886180378744411461322116170695789549949216203053515078990318585121846903735619364908543184409724916999843341065285175217057082151630182093701819391347898006965299395476950413465604809905372397694486744654991099359598133103020556175570637791424954300184348174116802738614795623336529724364984623209263329843431922058428117721150688905012515569960995855000688310614449288776902358375400406742359433854465948934440139078870908472553969151400061995472367448916563201221840702221808545889502947658932439598509573493348703046610752312282393713094886700312747969493264044621620903976405522300105117136739579516838235513971613522086333792089851778744900436244353863386793146976767101916975845758506376537054569531539193207316631977510635875311404645100077700480170749988659942012991735258956873554675179693154170040659882592490971615876517319160526784588403690268098631134595574584845016572372848671894074267216051740307560890213081127748694393157307003327069244873008822)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93547167009713169610620831346814573820414662125746,296215310965552139463993524,3842681952546502449131768654005,30586745259802338931347782088927414,227305210955813391914641591,4248764971648702732980424550584,227304768089831635495463097,3763488853161210035821708486842,309522350535444721643169987,2535534550886916590675782314190,2535534551181866324276317563087,1328613910138986496814826419893688574257360,766340221473726144171595481642876278875114875098868101,20771574454571847300544948117350882,257528946850100063522171364,2535609505025620501427033483749,93547167009713169610620831344600153762689773316582,309522350283243142510422503,309522350427345129734842857,93547167009713169610620831346076704057466280061421,6277844108440261588327118532092509566473693520685733095928,696982703574227486886433140666165929945593,1897361961975546697091604254412278014664451162395748911199278469500620883985017343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 337865992336487332726256432127506430919736924497998500210050817028951029478217167045308343784551070086987411358518310706793936078301374880213487694739344553241745449800985643141736074743295066756625201814281399593938476232468078375583535238750639593598258442048389641545552280762785786903758307750470978681873061022912320348072633646366577662011605804700368380220028726007534623770516443505277857202313119627667228334333453514391552646452114101888102058759608225999009247577361616877569698293368594940155502679258479594325421726611094236944632320259769493134165036179394824504814576585136943952945972231812824848875409454718899674137192256418064654035069517309718502099978855595510682095890160140730309737752485922999880076561832036266242396109264018180154804706848652314249770228213501066165731227515255411856629839466392755699080018027168395490404050954181726183257574728884003797229657039159392162640921997664098191503868526694785936464728668741448380938226484527813354464780347814585762580380823951690815068656917573389155875955941143651405198639599503769630000263159375966853958318474102620192747821407384810217394546454028157418295183129153184859581663113792097790134864268014022388668277899551274206918979394443021020897193200514131183319385599639522088395918104136705955439015774417085960777488718206911611493276355432547297264488844628042103126973552064705833361400391511446862054201241981887633721174795991364224848643205035821927187577176426980107961474328728958001398586239420610467726594112711270610760778951034019627180971981308017273874084874720546075107816643116239671357764813747700198207214007634315682385738213528514755453221225943049338682535991729731933239731779984068403684915628559592485371076394022915527559448403937460298931947497780711884624950783342651918696111936546471005189195288590283185266307139628577571162588199143353129824780225410805643277849723240290637916190803114186942110993337965442901419242259392995807050106975788124643989133911304883839940830722721972227228717760546832059532464181009736797807923487811594597571659213861507332496176706245714468252467589533757411140000529579946500356344537025176270545510800579333649794059828970050889249381615988130068807012089000323116358102109478381787394684906741396826764362170213606106137373512002055328816531694246747625651944673330183759791014222046568620550509919555039446021574526872480917406724324598204773196822819174013489346769021556572997526358313295913392343102577713162489159252178531890326373147563071005812766836405760095416467736469144117755988461683066853483469261489818452123754841371679358728148136510133406335472645911820027986045791738973342424411578906138233225736610259032247505134566277280045974136755789309438160245534571056118886374745539653350080838276101758080498601235249313082089881369443809705814484270524321731648353786353451023634598843672743466458945292080)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11419331910365377149733988201245135957358127647,51428098936341526760719043186035348125939965064952265934678564,51428221700627707587745781496920640912556438649508523528301094,309522350283199155333409319,473913089847716669783812648,6277859095045968778587988945251339161672122949174711331371,766340221473726145500904656585019026889251168544401970,3451284599354424482255025116654810283124311907190135711227215200725555,28558900518836120726630940724341301,461828554846766162560100919,2693850619857224027070871644731,2060145020667439529546261637692,17850382531872038398223483368843839,23285474029140240649479316111665736,3070244840157428127488770419276,307093872184388361979374158,275668145617477685215930959,45749042318667342391889,24015403058946036005546125238118995,3525789855851890215112350804566,24015403058946036131662312263232087,34683914569881133918808,295010370147117773816506971,473917517606792294112373340,28272896418726614095387101281058757669873240844770323694120839352909179488,51428246235524695702313165848099746600804154074909254075591266,128624633983424574551147841604515216811064440695405,421300193038797712567936180952753895584446342822373829587565587061,22717170368644487329777069427567222,421299992171521224086969694805918942619758481325739597667995626103,30107896902154591840891,28272896387461023145471629814170150672885536434979916646415172976660064894,28272896387461023145471629814170150672884887338434552503066919483851549311,1536052455961837763152743002218672617055844102688300271271783953605535021803179115557846985344,78947109268331337413777295872585884557756461109549299119827585,78143640246201842276006314826415303256495359612657902702176898,81960118101316944180418474795725564437492676281554616872413827,79549711034928458767105531657213820533709371790880427619461764,80554047312590327689319257964927047160285748661994673141525125,78143640246201842276006314826415303256502444171320483888573062,78947109268331337413777295872585884557763545668211880306223751,82160985356849317964861220057268209762800867097114884790430344,79750578290460832551548276918756465859017562606440695537478281,81960118101316944180418474795725564452000819476898255199873674,25560134975303300302391741019467978110910009875562246321837841366810255535223290931852,646734719126170316093663607788223566416049674727578994073546959501,231611567206080701607703591437681874312288284253290767362338802918867365243534,28272896387461023145471629814170150675544316945108242522228028769940155023,28272896387461023145471629814170150662251063372155225519962581382019033746,78947109268331337413777295872585884557763545668218475496942227,28272896387461023145471629814170150675545290619623553784236806212205882004,169105443568491918062607180331589188591535041220748640470975687675749027340232437920836245,231611567206080701607703591437682409590068063857637189299398596748623713872534,177062615351048504337093296301938322042124363633430156259731671079882463122618232378370735,231611567206080701607703591437681874312272995940611188814726336939263195916976,28272896387461023145471629814170150662251063233502312276469750866978843314,295009779797226828402895540,20284598508946780599894638330555061,56377825827973983316664,295006385145924310243322553,421298987491841828174198183543504796834552810760850572633591786170,24015492194255641885658020816923323,295005647258153567938292413,6277859094314593413833067601796179190680257560951544916671,24015492194255642137883793501072066,309522350283161771670416068,30505942512520507732433790361709254,5709682301696517112872505862614483629014395604,302259202175828145889716949,2416686261453242200233012406998,307103760557867022734109399,5709649635920062369688077963029934654043499224,85080896283817785163665322033730824921,642511599809138600658772494793726065519322,31732093114755835898587,411052931922660649335401180,2416724952245188803124070230749,1897361958552213107570307821057489914544671589514840937449202708492068055077300960,3070215825937757376390993783522,309522350427382523064330980,299847252377682208361982693,37193104116044648721130,1911609144309517997453217901293,2179031998088632935745348807406,257528946742000473761557231,6277844121960668342219769715606251920987796100454159002352,233350430349677102063463154,5709649632596343253978325380000187998443973363,31436566948994058136310,696973397598874853084086703286658026482425,29856974723800044570495393638951674,304676020545159097721563899,2337464144601003520923533880060,455783187248401928799529726,304682955638128525574449919,2773151323824055724554484132608,304670559425935047269853953,3763492480381408787072150285061,22717170333583424789534391629163270,32470107034674002701063,10304702158946406707236294840789768,17930907987840838667322257797786377,1911609144309572045047866600202,8207665252297924948940708907311282580214655757,84416120086088964778571294673829014286,3525793483219698919139366251280,37488251812315718527762,1350402617231190600583404881035552682683155,307093872184388356607847188,2515721464595820372257095166741,20122260003954167528436735651097368,28558900523671824005078462306888474,85080734143368687593267697174912051996,4107749086650346270,6277844108440127778408086326341092747563595523939924224799,10304702164988673883398495185709861,421300193038776756460754137551845099262976254537565724050730822442,25151356648452781277227803432659755,256315297474860923352918828,299842088370339622551300909,20284291499817037825601860537592622,2535607088944868703243995622192,2535607092486643565396229532465,2535607093372087280934288010034,305885979580635435764919091,6277844123422170001315451431134047618506238044893259279156,27747164064665387051829,34831578539479455083318,2030448970081701328593651608375,2535609513881066546688106081080,2535592584786602458078922713913,153551437575069246501989178,309513495017302269079628603,1257898213499882300444222696252,2931588309728621241824291498814,1822467788303400159957789879103,3070237586602492414321707232064,3723877190198438989235613903681,15416433952269241792575318232869698,10385792179652536075982462998850371,28272896387461023145471629814170221458929340252568404156639778927603231556,9817528122355640828064945041877829,10142413177598518121249085675252550,28272896387461023145471629814170150672885536434962989176183389540099337031,35049241881443711800614141754649416,22798626846204369433636498041350985,140908553385004486398664453036908522315,83085918455395565346629861907813149517,85080896432375420562882314982115388238,85080896313541645765621162123046726479,84415795567515961472821514555293182800,12489898257260267394153936120323303738756770641,12583341719239374955747270674175366080327888986885168183720947817947869303662289063735243414121298,276871759963927531099925332,93547390316616960958446714067733992818716460591957,305886717522455977111169878,871576285513700948363704839000,2794063140685171243881528429881059523182534797672464367834565083833825581559130972,20609037834441807618611469682158430,421298986486509787223810401780001166199508120778590409405842893667,1911606724244071301171686976359,168832077417662213403205207796180986731,37192960029470453771117,85080896402679373814427116549086620528,3525783811222792113367361432433,4468072241212074868,309522645611318701143829366,2476177510334555939558418131832,37488251812315718527866,37488252021224001940349,36601619232245187128195,25231872200905842596323598260546436,307094019668240366435085191,19797979183146072394007623774645128,6277844123421233217567289613213051970780285098696021420937,3451291181373830855369492718353375934766001601496971006138346873858954,3451291181373806344406053498760223199169144636862565564015706971351947,3367348040737029935094938872716,5709671415985387303434368606771769558005459856,286548627387671304760994705,29856974740725743986942751649835922,696982703330828668123036808334367241251732,2941451927078907481282826218389,298632424608897865702058902,309522350535431527503637400,85080409377227024261376313574648884121,309522350427358332196891547,421300193161418310847683318329391379249540901921509552350740130718,2003751406560653327577114483501918963641248,295011108070930515604155297,85080409535711157093089782210996251556,696978713942792017952130642326770531478437,51428246235524696148398842569505783599797473379090521526938537,168827209659172840849584784583012854699,20446778557612594255219891671804845,13874435973048226756009230633053104,766338394106199209756353196846626914178463647523187633,3451281306739450774213829049231576632668347717636566191796292280691634,307100955878227854523050932,180784176036588914836150370941794528182,220049884916461150569638841,276871759909884330202278842,2535573241235889101223127460795,299840464822645351274392510,299840464822610166902303681,295005647204103772118821826,299839283870492571555277764,307103759549111285078338503,276875449258699078823488456,207957674394377424649628617,251482546468226288100486091,295005647258153567938292685,696982703574019445250984350380904057187282,3367348036162021218834153352147,2416686262338794028548527598549,1361291648915733000280632564531544163822550,696982703574227486887171208517129172659160,210378477620868030871776217,1897361963742973466550947635904187266760461486744362342205892461347144656202804186,253903155925727317498930467992174472159,307098446670588099741789153,252573928227026243896456886648697662435,30507259837899193614943741500402660,210376116743724018434485222,307090182313070274271423463,1897365583129023879056943296676995063092853874631468005690488868748878489962720235,3783299521305176819833069087724,273244834823031467629718509,24340010752750362258767647353646064,24795018356953785478130,2476164204180790063687216737267,15254075620891415865506705872923637,83085918475215905487503445102160292856,270826244305052601908145145,128285755817443467521419882460421204986,295005647204103768897072123,257528946796050267701947389,6277844123421857638432848470661014968678201848990388497406,10214764992590466580865475855645797612825390079]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2934724096463250957002720397017890960823489133770557907647491089045637265902017011605865077616988337932256888239821794783454176534643897167519052091987154293943234132233164631539290889133003912121200031088241474999803890423655389017235118288915518596178600616614983836710714967318813216217104892882116840922258735873577694138719476070576530858265756621467766521108344860387289444849434960095249294581613346764166271842390426120545581900558725477857863199821094138516701651690053731870259764843755884120246101255516228036885244817463490127325210092919731096700487227383142461219487234991538639114010679334159186236554821826168916111774893856157011347192225005665773156378287941952022462348609052201537108133000012899118171576338030105777009506168275797001110893745376859381780002886919640108881442495305591404958275995052831273726939224276968535639212890708701056159148969298832471891541736933433263559560592232927311262844590434885240848859868259603010995957922635226721249289493529261639798523336370397124595207578295216344467416403524752853052146400150161205917033206630008246359070469329482775221440328967693574984278951751368295910952363093566928649052459199238873315386910478417639132633980749388439703233739076826826731868024666738912051253052035742616729861352447498554319398970544170621205697796491301636675840163283004149318669055853111757465219823934049827858875077919280612417993244645370254799598378577183134871854914544933444696835542251923482162308982857392891127969479066505632786229349721169818783317121159024687778379813074766529545949731790955245734351564634158771940935112794361672588788889894187797131819395055413434474496885973727299617961122011719287380170892317858211590258611616398938372857184079278787462836154660571146073272548732425370632486606639859071984584147312282817784387391237527711352629510500910608510800855886896662855827069394050475279422393257683650916316855368066675327254774488510568337061240467152871907693728238246278069262300528301154113219993202628821983963137351464463932286349052733989112309130775968788880554066122675025886662042457404789651425579092996667606935668610403065118886100747960074052799654227627996510835900353592056587456086085059207597777793200471076609212846576721915156986507187413488950531866681577449717713706996928879732039424244318244427367007756738882927086212347230814966420095853001046099877376108836583820684728897438019012913409935116051007206866142100611106019252895342947215321004756403776425571981429978767234765579433655968464350218460959252181830900701595906995888662201759145524527136771404408013474321341107273533318006469062137578443471962736913348912963515093912263909713561531701704205684910915619444416494764314944681229361564471815707739484565558111745299020794762924319456749154891257945581201256762334666756539165737788589408835757618288643369277850007426986198901599838921717213646713223758533786857790492482383144030819183754154195744725563720321782964574802266950197465519877314752181739604116019313509804707634780950344439505344482318051329919132951367470731934561951357574975687540010608150939538550608441730673239387891033948219137552121616615516457214083145841238701313792042487120880789790533885792125825850630756737968466969576969528446833085050379947211668117142578101873374238540412765638539592549324650070071789726020320243103301787300065416893693764269050757408120486661009712133290069686261120204181055249018720626094567532249877146371192420967826803670539027489829730093364437159321420926962458350315558384774731973638982930223529659555715966792131531349520206948326059304600242532018421237598758347642469708267841624173248995071720908371081500757622787340054403825216724396321046510275278898090985198860312122724352156483040492359820480924032508325757054341210622300334014421148903966116845629830060768291224278068156032086664496585230466117937161851084974616607761700091180820416562345)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [18580549278815228402314608736250882,98524638211,30507259837898603319098197885758468,299840464858638963921333253,256321348637542010306767878,307103759801312864211086345,2416730996874286876269943761930,6277844121593865527286038918418256134215762790184534813708,295005647258153567938292750,168166490389055809628385460273288195087,3783299521305122776650426035218,5709682303027043301730011855023843929941486613,309522350157131355680287766,164839931359627875479590576532565535771,696978714916545803743623462352656141954077,304685907909820435555658783,766340221473726144171595481642876721596972643860753445,6277844108440127778408086326311377349146544459155660876838,307103759801348048583175209,85080409535713575534448358878604602412,307093872112330767941446702,85080409535702692103018822832827575345,305885979634685230510124082,28272896387461023145471629814170221458930638485292560794019716755134819379,287752387272158597237550132,3723878398533872699523302992949,309522350157098365767035958,2535609513881066520299827014711,302259497341767516307958840,299847254161309967449893946,270830672082138219718519867,304682957223472556732755005,32912919032622482009150,11374741344233143026665970424520516869722549312,10304702164991035066639934303808577,92813472138743315612652556377260917786751804779587,11419359169508906386806140193119928636891769927,24340010744287881575528233358896201,3763492480381246631096749009994,303468865883226714466298957,1524579330232796266084463842858676282600528,51428099059074416650885071804415987018629562585383117589458002,170160981320802880477821166983538060374,231612340970128760072016902797772235154649413908235131982326678805685067983966,28272990837786349773617385805472801095717879141024659549198774996502457443,3723878398533656513543022619748,3723878398533818643129607957606,2456354751309061566943063714921,822202625213125940523849589060863106100330,265995117098340190312311915,18499736590530773621099648954543213,236621082471253579376333054909648612464,5709671415984738177134914958935709228513504374,2476164204180808097878546820215,1531978384009168790980206110841853860905416589092468757143678614681499097358563969014482283647,11240904201946239534567874542024647284098215042,51428197180696495570457180764824215659338104255741291551829124,421299389569631894806521620685401645889187349935480451786444975238,3525789855851890149130914540680,11348474214097598814362648750296093761662450053585474318674328994355332410438337041782793253825678,29856974723799896996555999982038160,29856974723799454148540266781781138,197400175209253154515704488907918060696,85080734143412216007620714575462935705,2179001770811017834515887467674,51428148140842840188690551179225424763300130662856509752159388,299844891680778949317242013,31073919316944844212372974356311198,85080896313541645766305691673683799199,231611567206080701607703591437681874246938782952154213108799979291208904223904,28558900509164714061609924083756194,22717170333585490824870647099403428,2971186667128732985183248460966,2416692307115520097481485233319,1911606726310196720415626013864,170156437684668315450845627099655384235,6179770391463125556606627560189934515412712905877479861422,1822467786679834455706182003891,8544958609522701427473909926692076256612861659557013436734159863196726647631205207645114373188806,696982703249649497591336151901919766654151,6277859094312764573053710185618446104946524236051322907848,309513494981273472060665035,28272990837787555197859858524022618368465471320260155669298402070441110764,231612340970128762281728383086015134355545494209231777569503309650993366838513,2416686261453242204630790319346,3723878399419406447471489756403,231611567637489214624184135067488759411916876469264475624173455463311875058937,2228539928253491229706305449211,28272923437911445309590313465652844186490581484179131876310473845199383805,37634745028551598255359,162183666115914681584691928581572013312,28272896412144595866102277112438978980182849850749011473285274758343437571,308303831273901293109587205,51428099088994276698332568466899552311331407833487244013219079,28272896454934946362383315731925301503485895388080538278173660919820070152,6277859094314191847969670518830580400045184148631216074005,30830530399284500837738257286868247,2638438572750218277232249026029382974938536957487721006725458221522181087408893221,421298987663589095863052655414323877230545011321125265341819530551,51428221700625149424678901205691034113488188591820174376971577,51428270755453349556556664360449505116615894385863769529396582,766340951823289303018734080147308220609306817945415021,51428270740485015385430341383243147396501085495786237467176320,20771713137712811904922813915311491,51428270740485014760835247929371010320691611468808700862803401,233350430349661707823132133,70000534785043968282686223327805891937300374950361132807140021645461960244358877560296129863162506751]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 281639800399083093693003477396917327834496313460407009462357796022815669613005533742625990703375323023139346673924844790569334751351607099326148554607480191932854039914735502455377101282369604002656461346417103968771816450945812219071808798716839432059018712596129664311725289986962243192016428478505730908917433178930658996746986618747361867121927922562879107280441402085519407026783814082636104116757462828845894992160649962910152606640904360157642303011822795693855881317695624151098327357868081138767516806943264388212762463774440183552976833857407129968598764211454660221672903934324975967370314620976075106600525447976685894214489010001941334273191931202656585440217041669069448978482355388027222516085168508209749788642124385887927352947812989876012192391314845415388756130557030654381919518345944500070563927789252039357168139224590427754022495460881824893363074779696935321645074718933978639570356047745718446449950263124719145516737127658764677896737811255828908723015192937520655609770902190856481802751298842397025253912481985694976473993231429810725662603204391175932983526330572239928136788055811578355290485623053082662590721981439317623808596543192992692263221218742049250280722395050870023952125486899477872386831460419324355865559543545089828542216388158132961875350825358802917643236469854438341066631897993345491695045878565113823432639580258201719874137147378971932985914294475808799285260894573797729768430619027677993353182625972162188367389043135064895460006268633385333153057956712253168050470346655162528644022650945015633318257806739354102302448072643151684856116584688961993590385257493135632093352025269649958788579382606280937884324405101833810915399787712182267183577604242324273668872328449153410329117239962523117264683326576782638922165620881941912345184352902762594957568295062219629107414947316933499154613991394272692292065406327815237561466301473191738145156290407523110654969130810231746373094573752946508318935758583109396158199387731736755831359012478003898241356768668086044517595453486104495526046765384467594114430530107592385372052492273007525470725244676155915922649205714974285103453948470332615536122454877699122950173174841423810983470701629657702250727914647225465956330106136850013148039108205130613330738775834422936327040145173357631650884703069350369027655220511644625665571418259563294343458517711622508436651167848126753898881105020129918740452775980442607337691793312487456439726206918649770591215276772571412638847700363924315223546954639976877988693861880668069613370255724586381867904489069650690817158587350585359711314794413024822744916599773136022191841004055246488363710039979802798091566123886548354316369636853192328280626885789960196664602525477620201878241085258952922956835267909669994160659854495414402555735398976753297003664838584030838087397444745783613496631609122250821453975073715632359403692419124713579331202930183222284712659693242509593312407246066513140918575430596546478964919437858302201963118868551330092165281228628638608989740879569728340733022380968765211812346531266246440617924754652614140642744832413458696887503756458558633286217968457256806004425350939173210366350912616976601174934077207382480026529191344018592764)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [23204007592447390921342438517288459,421300394028679830993854387976058397301892632776257437821698616913,766340952447862639007970304833138139880191472583618254,2535609509748077029896919756495,309518217960358054099693265,166170781967992960703686835388465491668,2060165573882382726713707867886,31584104822205691113239,6277865080624898355348023481123655205940432562559124909851,25232436770474742363320628578234140,85080896392741995902466571761204637474,51428099089001584429532122807981014599557445974950232035045158,51428221700628803892417852887449423916374619998992515565236008,6277859094314370428159153778504825495153758156738677583687,2228525421439308221873092341605,6277844120132363889955136000214571302089775508304776540006,51428099032131632717712028454676961197669514245049985940205460,16815453413888729971700099445432320663808159637,2416734624242149623488997404569,89159985942955773427833018666789895059696298274721,127330170322956609689215196297731405330509185627604999093200952972843015459918114698178559]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 22222245669738392352066318137111854186012877933683950665607603276743116568403095858004877911722234577857154762779121643737622927770950062069285177884465074704724305367681462430886774891793429184312254161441393038073053103299743431954377224745957412061218390219944423917400892260256685754952900152128823093794598685167907665078536988570901335135919363916972281191945948952943595802512927927487222785841193330899644047165236099777890363966182978104920615188410509513726755486574925426125045690839966456823465792423556793669461547330253441471620902273534277283777428931183151563661029961801764185403727221484883442899766842181201399399644369258944508852976493579638464786833443406230317098382009995613975225367576194848127576851432316654457425747451273186268733899547548422928656236665811871138510186170404549009554755909734464685810500476460607975952786606007452519265069926939170498608625555220812855920978059349368527399270508088373320227678715546990148014193531613848528713907395952042726428416666168244001319876062884082286950179503651443161531867092763319180860857133890793809449322368352284346225653417438920727299976551353370608387503665984354300920472337486141317948775830208762594688166774445197780267914881687295212765660968515565810133346473731086833264600078719514372006795398353083860238567053565522962508941406676676513292695608899293292710591527948196985533186138003533333952821918371720202477301734968198150119340073343248338028176396188039113200536032848914894404357181047194464860817970507021617370600787129442962552889379256399858479448033224376408697777056062821922950998037331060624823860804722067671216280312939800234341096652445271669346129467256739049274691761526761997900451218302279440296252192346298104378861276439471119162923876673428336912112359822276177958347499715209641239062130547641405510373695235471546241446501161361665280690246096927627149763947899653212731912115736514878536826507220388100536795161789190553194785003902883193710445764192167712081823898966725968810327052765523994932889051700313062137146127799432330972873991302015980998831340408107325438469244922723899576683326039922511365831371579530267433779488892068056739937776905168677903735976536268334529851567993624356529646276532709452066940427645132686105797525769003632035929804707028470198126878122782938467687973520828074082012548939932640083503371395607889708549453625760247237942127924643450781548313289011541129563122588056304896596015949785963442249285065373819767758272379461729571418074047716816471199819859534158904548729000442648132569893758757784678635391075524591475899438371601039155960606467156747274936255586541623428267237698496652626295150272546245477023710243674109935152910275887841085812953727765673282531956937338941188414382010810542585959547332773459796582795691513465617808387602258948962014186099772130127876207715344707586008159727324000230634166960864)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2179031998089119331102979895340,3451281306136652836222163180314268614615503840253627952467990103339055,766338393749251162998784047658478531882648312680427680,170156843342771164863274985093295780041,11419359169508906366997889900846439068299997522,766338393570845201410539062526192785701373444938412423,218840958754423412643082633,85080896432393559910628975008767979916,170161873905299900361876238717496865166,766338392143570285450205850391896063205573617922748825,696982703330798934589404045295049274864027,15543189207882315394405479256838402943693538862618117574657723637105856665914834563492,642517583201160738647703952827387229188519,84415957876310391371615899266912563634,51428246220546128967877281915057937987618936803599428428476892,231612230515136754572246243735003017658301137626529168541499610168361896358399]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 11341951127933576268004744767724935028832194591847420104286342699573149012078182532113199936776530982016433033107462395131381805857292607219067174999876765080965243363865290732063180549536541139559819280244719461801164473860339083183484781508412961179997384477002951428787320991639098730689419741782258377438670268213322934361184262033462625100985829956681824956644186963962885092206184503720048400717447016591658183684728398765549964903180089281185208228625156489174194126769523466903563081111588370930282534636512327378755163647182551974580444825834822255841518157069193056535140168459783708466892448773842118488247206249615267413161753677665420909260582627009815537552608907637845693487877805673533372724702103240585545132294750704602574878891611878967515565407445613508895471826904797191504311643304288416545306517854681123553593346935609831718514366632613168170161773121379622471968172591611639235674834773216004275636610989151958617259460516763195433381825793330093464700148156242599051928742651170938188564162821168530100279385160529518075086568700066841736277151166960047351222105825637772552955346801252678579831140484235786728582077509888052044072455047862310026564629644453592240901395867505689116943988393194440590507632629492672301395627511142500789624167688972835204470714308736276908548935946874407560886144626268572765121940112650283563709111375558246569371511415017641152468596902262190611850484140644239203499247829256022528878176770675143706366822521215693671011717758970872779332546914164285116733468021585732855966678695691749916128412809377104390328382819576881731376897779951528811097267049112165266718819979454939727683310835609396574635718624753175917229014890384959673831335761412422276001795867156992014064637492465737244346497315385101163603071468963614828615390729575271651571441945365856827331186139032171897250369960074754599837763650746015290437001345410322722115259960792137228125125319489646625537473438934903617638657691510946840367882169365586148615179332674333928357016005760638126225759212401248201735916593904426008053446044065386248795529569410166099811724752716242294855716122999812030335121962843490572543155486649188648780167240050719324438935636985992224067757928992889832488558562868483368896064983061047809039204700918663942192126588810080297172167679855961966341004609039161987489659771025441525195179430356119034968916329640624876423135256781252590352396489152064245850013441167075832371500290717768781055944150115427003461372795860827965440879472405114336663076141919916186231159563679755949753604377771344457338739676417559722172387844998427357170385619756308212521015806899663803564427456853151512402062472544306850215797721971640871071163366778090166883429380630717668162009747049157233833260207239429668884379970410680537991223837013888057663889559853002088293349753766528071161223091218595224)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [16772011610451488073078474793501454906436498193,10385792145795528748373012304933768,2535534550886916603874754474954,1043085767764001639095936270348155246185525338483692068025661400708715064942887217854150816716,93547167009713169610620831346666999867824986797026,20284727257128865654763462301922277,2535609505025620501427032962022,22717259503954093588206726867989479,658865096222845454934085231954108244079593,696981373615926283982157780998709385901034,28272896387461023145471629814170221466906980084998555614868166717918884844,3070159005391055660314035696621,295012731564574960190141423,167502525477800362327216089487285269489,3451281305534051069626869596182287781187243089365299830578895417553908,2047290268588636417399457410917599030326262,528174730681709599561269216942865997509628,170161711735163211439940828128785544189,1372178030014700600321407796852045417460735]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1634755298801827240426709600618083955045721778772037565286626184967938686864424950687763106438074294765682625132233550589611097329752390195001751067212199036906082377473448958781947909311060830848379554662969351710095887015213946119659713661481855012921864721709392087363636116965904874578184959534601326661217664951041434645262218767066165342282050750230803522852837000194569589513152087247250854121861080097004094777235165631675292368000612373050329287193330421232850830059896923655693453587449347565443158421051323785291283037744534253298872626739593445450848225586462643057144001533896050525542310498089595114415363459682814530547375642148634818155980776034812332391461224001431077525733582240337369145737383190203828509160578694191881506519479256468179110695809916798026660480239655673772834030643421946730500054619496067083527399457559091017911913398218244136562344877553072341994453975947899890286007837146858406297991004213827965827654053190724200434729166670872634977790188742983310123211096633055770301483219860894988518769899095547431025161551233017871512201421354324006095452595922014793452152825446297305520999866381837845676740779930127249817090865939277081118247838627843549965020081944526963912761116705151206482841138408072809165804531272467660912413231846024505676659665513505499895498405768005496447412872733418264295898960123736847724353944487794933586423615024022022466425440899520186729031356257230526095047761863889565115984875768894391935530997893856026453402408891887515708744290177027371198183632653152400971079774722620384513397843086138121348110689926945272390066126726173485224896828626364050800738259070651154126224333402203381388622995339666345086441297696982055946236898273641126620539534147874679843855363193772965710651391211995682897945200114358202192943587396951624036898021098659269784074213169824295822133315844301519629361775537109950670322720599738151075901085216987109616800235620331844922523040818397471786668954644384377125204919091832052993493799371619676771291782765086700627578174750513904647186220359772680952834241714469937352930828358715194018766080290992700221895794534293674124417970254790415981981848120053493403596942607044638727122803802975986115657246581803896279428072156840850218684295231549788100712374187449571361793452115635986901058311013592732137057798702751509209799550441469073032097536135277785464515791257317235685162160498116492243526692170464946657606633005518970875191448674792904076094184444144021793697947335458930857792762527785436951280329079989991948492590986516030449176292146828185885345844650413353851966772081827440646477694523620237749326006349415208042062338487494016065202765113450164886307696816417614308299320112381118698388203270307100135737650450812044543282265153114299467312321484470260112303092212926068555706276039901431381496534778666666075753656)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [92085308751017215191335160199540049857699213685762,3451292827682028856161980679393983413619544358300636102081526047257605,93546141175434037201857270991160092961805699265544,30586834430170941712698260366963721,85080409565408413800796561580231373835,20771713103856247263142337915565068,307104351286022945667331086,3451289536472046940256763856112909751937966916318453138247877503005712,4199238910695999567118928196625,196746352562501594857970170831886398483,766340221473922150138093110817347739712465714552386583,1911606726310358863194471576650,10304702164991034832428563350664284,766340221473726144171595481642874655543621990149928127,10385851610442138153620638331090243,1911606726310358865399400904089,6277844108440127778409415635624988119402728708523980895724,766340952224544809623054583485293522460340241124701677,459410260233473144847775214,6277844108440216986836721470846226499317279237823094207983,11419331910365377149733988201245135957357999600,231612341010571975702343883440774695341014995964660996035031106592515920737791]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 847266232169652001244481262695423536521043837925964285283474545242419435226520687177014790998412017035952314145145390627203067988831242862001156195551556483361488325840386083014414555467842380387505143838262989996912833677287177593383692472372506749855819186354200111051178879874960948047909042500409298254583639274063058473800311062642470505003572066711391316008183227760671650328913606041110184936599615715519926507825365445379225813391247797854862752372808494611029326992347615271806274501918696114916391089114043430709501281441677509509083053794327441849532033030580950852117114454620895455172787167779067562230600528074579379871412982768204220135754097655632165667344331230650956647678654777802443402492088831075845266622359458080383949641869066728901543217430546541639861086882798706696274718313992907130944380507882333488735379061969315798614616882884021204809808490366510397724376924093723366325607641484770173882451706996246195509636265287661934390414911996832180859591881878176897748751047439380221244710110282050707183113019990523527015135754897291921848423168582930596485440340292204272281621768498450349630210727152910017583899295557244524044098041765789927988098804490528821569075283485970178449325840583687841687368539388468944283175230495884792783686954877328832991183542916732670983917606702567110976144133405734341447823171951569461548571726092934692698241674076564685729500940532717827077908034177387739263890920137249648519524461734355866266850237546766583133116838745925210835562573559517768094069492368007027002100593163895340099975957338143493157413382335418323989082148945216683148990853728763840062653474740717771651701131406002106563446859483943818163635951446349023901108502258515451546781510758989060305450714440954729571111415151724923038738155457356978164876158140988172051588310185220601666344166161188572636566156331253739987859217739931068561514375257198110401679267808211963703498266072281615725436350565447588925789195987584752401161750463202911515058928696930932170495751530094898367044098635811824989541125229306166762037964182470247108052128395613764312823241826535332110114883405003780918315940362423803820490633681459335480931281971869355230010835512211818855270595777685218665497544823676365844978787551330972271694535270348998932574652203301727213590764701996887031500683641717886701435071512683462036514206256896996600161388276948360155157831920975654731213984275337749007805653452291360085766102321394543895365937535683035356719851582099522269371662644316712392681319845006563032568678044217330361400677626134115434042538898879001713191487893260269860018772694135958716517007225507960760333373213292994673398841331246949221108644700030776470761715608878643701032912663727879579647280460603540906410846248666856650520355381020484379655386016183228987282919236495108846073380738951748773656956786230209189273)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [15543218858804865443955658210219369383337188607081948823053032214325214819904938096135,51428197180681513528234260107033846362915714203112577166784019,1862087914927247936883016480350,20771713103856247263142337915434597,2535609505025620501424885479047,1238086335986851560501816899350,309522350535433719815780187,2228549600398350246456756680577,309522349418468442579056581,3723874771756197669655498504177,24096701077766579878466458955331571,93547167009713169610620831344600297998830303786996,6277844124518474548162930933011696882165731897219852154869,766338393749251162998784047658477498864892209251366902,766338392143570285450205850388270319286815414908499959,766338392143570285450205850383433582540328807737735160,51428099065049033872303055055050360205066607653193743179593721,51428099065049033872303055055050419633442934037109424614946810,51428099065049033872303055055050419633442048269134713385793531,6277844123786117994172094056849813147653156024905209624572,30107896884559181428733,51428098936341526760719043186278737046019488082165390164506622,37192960029470448072703]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 250107406273979726703800517953278212361002393546642869334857048071765213653497187163780825089875469148684089628303895400832851083999606826076173633661281664684213879411485723916611268230406198997324172967363643081813997082986190502420711703667153535875381904669523883631931362679299691636802059354908213043801946194950569201611608188548832271411395182593916683052548199633828844887431005450870038022254839312656395722219996496978465514204042668767527653111700312537006247244406957746449045582475801438608546350815889970568058927499049381326628880904260290367996522497698123901800687794043516228648242984403365031933775619311301993027994098222894794266106491268360210982384484233186715026870880263508926280269880479667201150909631938188370411051650793081682265535164690149426293460694402611782275740677910862639073090112898377182002669154086736959089960876378213312689540223435405683823418375978623649445998709645457550879424525248658986326026699820906501459517613358162553107695790506752536020228540083742186653057997692885475160716374555940583990848939840754747508141082062485708009992455806183441171984396492338058919260775235247886599250521897255502358700403382727596364789044580520947512619929139091823057518841137483210929385902908265252342830782803042561860357136952844721292411802052581111972777564245946509836869136453808130879798478253455600682829975174985519016367558686006421129633693353168363919931636922270627483793441659006575395545033519865712561993208587998935289771004954471520102824128730556811679092125608671576752577701725305897194196168101390473935871787142593439053060728076552831200683698136258313841008871671193468404068799781238771035019799252391633698850438171861920292781580730777520202594789612557609852916653178426814488413153818067258481585036737731611519722868795993380481311298261451223012541006232927198367419707121152794378572126259055288795420667397809867876104802588306070431498194285079691128656746609911988049860032316251238643637351402209645777028778477484216271667445919055298587471605130526688176938922154094718485401543651842790193397587292476916351032349565010233442308546201202267541758562250435254250519171544027948570213684426530353932690957328168578757115035130238308078194482830885854110263902779671948255638590311026843897951877837625549294603910037304010638910770340829830479851833445368214479354194634223243733163330816813430679890764138755286091857408139634018589637130134205301860951034858768952386558297913016061079471613251367750109291018882831020397642304423367786298444975132135318982356976406076002929570534380559184087936924716453436310390956210065209263155415383020465028984150028965275202151606454631036960140307684409194083510126920948808664595002232987945895136785505959139141915605769663259463859763778748490527786488528940679988487694000924920640835035908189278728367274843994821419921988798839604048034910844701579150567609656209834027793)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [290168320431994189867563008,51428099065049033872303055055050419626188493351446938337556481,275659882268902548737275906,34535439787401395222531,30107680711777067644932,6277844124516868801947844754825631845162870545597800527877,766338392143570285450205850383434320860451718856849414,6277844108440127778408086326380710456336272410761661659143,6277844108440127778408086326459945872700602341309606672392,6277844125980333128085439238826016256310226544458873583625,766338394284469047763519003055336508295883961511852042,766338392143570285450205850397940692591877139947993099,766338394016860105381151525356907003580388085381609484,6277844108440127778408086326459945871667278428407210588173,766338392143570285450205850397943201583258345070278670,6277844124516868801947844754825624590722509142284693813263,6277844125980332997417010341185646286374377290659880384528,6277844125980333160752546463236108748794188857908621883409,6277844124518742287773742198129765280720852931356917118994,6277865080623471080432063147911528165282134062088431482899,766340221473791481709195470447377803863211915559188500,766338392143570285450205850397942316139542807011801109,6277844112824855703300621409196130211775692129365889792022,766338392143570285450205850395524759648218728015214615,766338392143570285450205850390687875778139493905086488,6277844108440127778408086326400517496226662487437004388377,6277844108440127778408086326440138831776888351731867858970,6277844108440127778408086326271762058815964638148304451611,6277844112824855703300621409196130210004804698289772836892,6277844108440127778408086326271747551115689337051426469917,766340221473954817245317520909840223674779164300687390,6277844121593865527286038918418247671439877510018427664415,6277844108440216986836721470846247051499168731468716718113,19797890003100454867122787192322083,51428099044109004903170479328283954864928198970435681962571812,166172485690399667443894345171471874085,166172891338591740477356867312026040358,6277844124151493392615119025274709426877388555337231382567,421298987491922645195657708528551005947872764869092259832314345512,167502525477800362327216208232658155561,9637098299356852711642736312571519111054255506536779626541,9539018584741435824707802102833899323302656202717029087278,10029417157818520259382473151521998262060652721815781783599,9735178013972269598577670522309138898805854810356530165808,37192960029468032153649,421299389569763594738280219435979149366008873304071510186257692722,6277844124151493392615119025274708218099142893297733089332,6277844124882244211280570484376550633571552457211489171509,421298987271240294155616459235772552891690839480369570888027617335,6277844124884117697106467927680686488899923686270900254776,51428099032128709714437366648840553811078973062798840180389945,421298986486509787223810401783324236169162160463616196882216663098,51428099044106081007773448789249301956949863610894930152929339,6277844108440216986836721633115434656795342141866114431036,421299791304283645894175447787011723302599700794119572110970370110,421298987148562827020239079271235306141812096224843813295526131775,6277844123786117983282393295723790635812015209139177666625,421298987369278104596087794522236026676829442810713491753145874498,166172485720110228386743445378624305219,6277844108440127778408086326341087905218660354013258856516,51428221700610167471664422475730746316550172338435707303770181,421298987148562827020239079271234900493620024076843021091539925062,35422018535405177452616,766338393749251162998784047658476465667080096421656649,51428099065049033872303055055050350301546293370151543986600010,6277844121593865527286039080687447365994247066707572439115,6277844112824855703300621409196151973326195153003754174540,421298986486509787223899610210629909131143054125869423628490520653,766340221473726144171595481642874654750959868430399566,766338394462875009351763988187621959329165674206869583,6277859094312764573053710347887637333921103397977345898576,51428098972261217921438690584134876973950671791118078530959441,6277859094312764583943410946744475868276475257767201224786,51428246220538821236677727574138675558726709070682244718671955,51428221700621494243158208164530563699030366073361408759576660,6277844108440127778408086326380701992970001320826832828501,51428197180681513528234260107033806748829586409765231301769302,51428099065049033872303055055050300776691019553372175844390999,51428246220538821236677727574138675558723757357322320529864792,766338392143570285450205850388270319286815414908500057,421299389569631894806521620685401645889205484855810311954103679066,51428098936341526760719043185791899787156259892169088798439515,34978161645170424461405,51428099059066742518311236511441321732542099444497396964669535,20284727257128865654763457466513506,167502525477800362327216087286110664803,3451292827682028856161980679393983413619544358300635849780976103635044,6277844108440127778409415635624980865552482971584485013605,421298986486515773900115331392900839567664445062390474457579305063,36602159508052907964521,421299992245122912396466984284892242572767553487948904666330871914,51428246235524695479262144427142019111326805780884107998836858,3763492480381300654498920675451,15659694097567212688447393966241921,24339485793635942417332294083852531,28272977357814421729551990943060313535479261223645300908339021982817761526,272039746142370141999675640,28272977357815024968944500543122740986387067157826920298049708570464270585,766340586849135476897325032564082834542347912161868143,51428246220553803278900648231929084469231980055393201963972976,421298986486509787223810401770027736915432458751527462261605153137,3451281297297488176937454811300067221135780874667900000166752098072946,421298986486509787223810401770027736955051376302233886742058449267,3451281297297488176937454811300067220811084035882708811822295519738228,22888965248492922829877480897585639611718715767388049830075839988763688338392739723637,22888965248492922829877480897585639608795489463494192713515754023351245144025581042041,10004897229164666037648739599087593315123545643758967929210,9612578370702998489909002760137114164117148428479965772155,9539018584741435824707802102833899323303448950615152867708,10004897229164666037648739599087593315123617710150172621181,9710658085318415376843936969874733951868819798690921003390,9833257728587686485512604732046758686558318928465609177471,9539018584741435824707802102833899323303521017006357559680,9637098299356852711642736312571519111055120320826108098945,10004897229164666037648739599087593316894631283801055902082,380875691403497760033484414509951742155999092393550967005459090528762044430723,78947109268331337413777295872585884572271688809518914805348740,421298986486509787223810401770027736955051376302233899933781604741,3451281297297488176937454811300067219513009821249002030808051847674246,3451281297297488176937454811300067221135780852905316893834740861680007,421298986486509787223810401770027736955065885478609107271087372680,3451281297297488176937454811300075197071851251388150294102920603810185,41634785245137978253983384816066317605712038243896728274380953976147065227,21614088787969788127086584021232705327407759232596454621549276254573244743082110499212,187506403315654023822356323513021559720156922741013291235580262809212667383252585215048078,3451281297297488176937454811300067220811222685165042739063633270323599,22828256845610868796411247712997404648444303707666229563112235847770519292691962706321,3451281297297488176937454811300067219837567988987505370205677359872403,169105443568491918062607180331589188600517065131447826604162588629022739866366433122466197,39315798472616348821405306846341237052359237633462563257298697078924982678,15543189164459729777215961670103002282761414922530830919966507735909131585246605588887,3451281297297488176937454811300075862659543467407050245951183878830488,3451281297297488176937454811300067219512871168335758537977536807483801,421300193038794703699388543057248928165659781570619187197598120357,231612230569147157889058939894379203650240559884608617331957443314812410673581,309522350283243140362942894,696982702843813119293798148591810379397551,766340586849135476897325032564082834055930550338468272,304680594544959083298568625,51428099089001219054122790082251463678348823984168170303404468,3451291181373119654703083026505548977842976764535069813868750204549613,51428098993213305394214514819502764071979648077289557676669422,141430461208840598620311705386754631349572505068130610940673946674378262420019556261926266061804635699764174118117692927871856375591429192191]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 50499642600290210498836330515314675208739174716303105444489269417461229467332749895028009395380035260564389269238170673704501808098944057610508782058136756495756111010228041749214107671492107234491040674343901064554145605793892743077898149078127875482741924280052982781224128262814080338872528676320156860567616889767246471549195143774057450256092847960103224829471078842359038729066323208353684615039959249085544928481034799253854021679549166735646440469179858116564460170494553959759846621965059666777735542954304968993279804287466563332400751640295050576673428060691048497549980199253340225832612083322918556015275371086311737230607708832722433168451514069234881484877083029622831601886105292992698366723817457670793174853790138571152067111857337194032639570846439115681182970327336684574704280833444141103296919360325514304036233245515767767016405341366090818209360911246123565233019983123472702151479586441049668967526637052268255831884539478987916396018683351067161761659795741757832027644246202841397945630432009469184049464735598491339649829873193562496184097802513345720129586756582225596525960285638563681337798623709711167256219399018558179894367265534888458739746324154355308464661738412532965981072209325570489207347602973363713464661825430865152330391278676142915232060758432907694527707039191787334473806929664263207652985726381533864028899073175921018507993012308742048507660705702846218207842014544390495882313380030765376908264347972453588050093871757582005904657723050659616732986346784113898027917577908420966199917104076798065825664136386475196927804626428559102319270493911890807817355282093608532625024810205469455263863532935849131919791946947496752376981297731696162800009362104506606288656584477285103644219371022803636941967958413472876715189805336531313180292501518772856725330521490812522711201829148422551397901775770069725007534157101563812919613446901691232547444501763098218471952968758828437929246230767150232827439457939301190483157422768266614517014687678082295100295378402267043330039982227195223468109698423935718205792518325779379193391888824912972063869515048690403282188192646355215870372660095893812137398112503426487776122912054830274855789592818689148583915581076427398471947496347348989470586774172046922369324295375105103546202185346240823324532642932977700209900945759462445696183056120534224460984346882970924505370485259665958477215700806182453281051847710739394010635343830671414026958224920475668124325498518698936204366750480891012014945219720246931316050980222651339288831215404009888836263638651460198946933686283383459475672502404195925196450944025634056306906290441535175188083103115504988380747137965386970709211015844401129714723180960882509081370197256636442399587395762934420616056019386966680520377094941406561892677239595534262334271539753960605668537392446388221776137659761969679727338778797514957451024016446739383448123526803766499002096729834745081503514136079222997667084706808127629226385021503604145977308823438740696683239876212769120321810816208585864079986536838592011985622704327108911036976431268887489498120030552671194276290740830171073180375120768866797689363532347278761956406738881920960482907613173968530460717033743566103582662511929239996548466866433048802832729918422864871713081709212790856786496315262860531496390470585726059940765381705893226542975668233375628785114703383674297297024747939166019447967546938372396516464417409700480136252810)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [22717774497895491067482793799629453,309522350157142350796569230,3451281297297488176937454811300067220811222702092513187068239315810964,1154353441736129010178802255788054991518357,9710658085318415376843936969874733951868873841881617185457,2179022326682076018710340090571,10385851581423638838244436716862160,766340221473726144171595481642876278875114875099953878,10304583307029900516083010196454104,766338392991025826248742860846262043964690247970536173,249915471938316951766028972818628393710,309522349418468442579057391,9817805476541227246130353054202608,10304583307029900516083011270195954,9024429349095976924925443957699133846283950257258510039798,3451281297297488176937454811300067220810945372088985494645699850156791,7356828743628828999465414265296094447638184094397454531324,3451281297297488176937454811300067219350611887878734499906763840699134,696982703574217583366856853408537700711276,6277844115382483568629701516052591967360272660344430410729,85080896432399606900838214405924568043,51428099044103888755317452434871996409141522648148240269556732,1897361958552213107570307821057489914767570137183647784761409765370783211121327103]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 415508331598456355958604848615309523861352318152636219630392351967097607844368374996086236874242063726482320112564542098473940496821036740663312091079600891538414163586359252050536688816384386075337141316645299204181099835223294807611328117874912642848377464084529860196632932424314373247752959956476670960910675794000242937526172352403086960508366739530816726774419896359992410392135904473987580636116087643158206015263719098209396904460547247555163726604238596095073648643942688574582010866606035856272308564153465860406796338508806199226538822486177146528233759253567692118302307294163089773256003177281163947490276017364984700017543477116995600656768532246346072117497637192584833298796802525476643282815748102394278276018696064008541833817474943946988890469803071062080885860844909889251983791520555385488086520133367631171011871294022522602744170743826487930996581983305827799617412334191974202974040766336999698203022512549922996492272326191175212448368879783878196049051583204343382640072196658598702340413448930405857625336970160787058073032108344606779412141653988329963748643053222570147433316101519229568083180865561467705382712052313603925642336798336693838193115112759938100807118249260559026033999641645991896027960287709989128523507786877487340521749588015575245311740360170367788201129994794795068735319948881243078742084251604888858371292569158466983563337091553979818024842355607280581807640495018406499834811910606412127398578477032248124346415776408326431834624001496605696717976081072235355741962235410280717683983034761635871168926724078915051599505982055771558931897553807057467356069942253345799680862801012496098581846425735885705253435060389405169983336266204712336773067755321371413678794243939779102995096948092709634724285867095322148710892662851774130428938458153543978829510544520058776435591014615615275764662691862378885238155494375807242787189941804356976272583770591693337528477194754381768852293672909300171524698028754089537486426121345326228179524371699181702700905565689641043496598059027122459144323472795064540963319318671596129106425103691810070280929030417137961078071878807809814190605287286924926809166689077089615614458870900583126811257411073031980636843581998925510970282825145809995567508494418944482987745415289074190141814251352422604721032540324002818896571662234013814385354143474821445720507909935459002382089174325430598156486585922768318515590010430275723487414422494824492309152037693151001495436862783937586641755215906922930447241111292789100039735406454440803390866834251022863302038933935134940868458463839971218590160286474696026211010511363983444371423614488156428461406416356789069800989357013019864760204462823012846232052060816501724808420482863328321049769850876212340860071540150394657727092105337295911309458341954626088491883454919380667523427920265826441778568291178255316586175109414725167525164)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1897361958552213107570307821057495396023348805584598383792710948866890532117265429,6277844115382483568629701516052598011989370733490303941666,696981374021623993657352540140665047923749,37783526058001260559399,2535534550886808506486970399788,28272977357814422146390778058582083008949652608529398852708142801028037681,4543804501660824444815410620578868,6277862089297448178607574554025408957946819428080957603024,279812878904908067903166835543838964947,6277862087468117826742886666764966576586381347722897472725,8999580154356642946565663949276990490669724845997729594582,30992789678531565426005931521195226,270824178864266266725858524,24339891873029890508270741239020766,51428099059071857774041894671655034623410058587379004909960415,2436561008569273250905637698785,766338393793966996246985541233633456578868242458131682,766338393793966996246985541233633456578868238700035299,766338393793966996246985541233633456578879240527199460,766338393793966996246985541233633456578868235210374375,30256281531265033845994,305885979634685230510652653,31879811257309774593262,37783489987423336545519,302267762221753456221338864,454573966659204268369427697,284125610047548080298376434,421298986486509787223810401770028710679100007384958169801949658355,20122061933547881705438965749529844,2258268626773776076794390756597,3763492480381408760679576812790,2109703731620454446423601921274,24096701071719736882810317157219579,3451281305934902773454455393403502029911607565208077727321148802612477,85080409416844726540150763723418025214,64474454428919628852693996208845962495,1372178029771351357195844559624349263772929,1897361958552213107570307821057495395844899282535501821284974088838049978037288194,2292227768602331283677154713345747298041091,3451281297297488176937454811300075197883187235106297868031069973003524,421298986486509787223810401770028954087822289766741303599957589281,51428099050092391714280827142211595016038837706729304624774435,51428099011180275995754869670768037266175981379145014651174181,3070244840157428127490381036840,421298987491916666558057810037264692517653570070751352772294655275,51428098936341526760719043186278737052064117180238536038038828,10304662521891426229021343541247279,51428221700610167382455993840586369912844402625947166938938686,6277844108440127778408086326311377349146328244577342635404,691536856231860154286297341609638661766542,22716853402798004572322498997697935,17971584615046546119112592945938607376356629445171179105517129871869673019799000137105,28272896387461023145477616491278168481695555154381047669418052849695014344,51428099059072589015504177745161176672548080605938873833930212,51428098936341526760719043185629620703285827684938948412259823,6277862089297448260296610668641300481247964073095857749491,3070159005391055660314035797492,13381775706440951060023480743153557737997417973,11419370061872180006122625013709279097037307382,6277844108440127778408086326311377349146328268781361872381,249914985160527571293442786789657198079]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2342153318133779979794045076977632720149890233892758080846213909309962321619636239370956458965254120808907324303601512085515639617568106589094789252221540278084853429843392266608900062239471827796168887356562755395605542326285153326218203676723008345142106193349955737291931966903748091052233753847271557979120675967201087405683845354381302591028486376781418686922565910124541498297587620221366451663889745223152299003852611249105058741467312286242991221148733309695385155418767205767119775144068925849198773244264208462200995774160769869512444594022822790537670657780684419205934217330822837786154592882361410585520543690363404625678324624465456695835485282768343710420421239856095102912808286979629309094664074334981552413714816295209392181755537577349751435923630410391136877824986339859186574995209228258774317422915597141825810840630917816566372269792309189210061974886418115746440584405064484999903359590944140903960199684104529617924490959201412946665835822523456788195808128461834896870882560323038561557607466026822114320525107270985841549621310765933206747364587040473573331728413671176186528343063317496374425370093179029838425554048383936031694295989158695874543619704775378071350816184737777895991762271255612707276089750194419185296990959215064729658322953727005672494007594085799790607069221754835978970477396304810273816870887589968574708078541077731894109673355524836346469260110958316138658511217765775832524793109627596218243733514869110501524132903335095269535116590272114780605041784295877957351279033701081719150100047434739813132776604554392788081633761582436263409352739029528135484341830745522433201764905864432704145263104336426942988116019964582537832380848197845893736032293601249583433859501301791175733264839200768650107905585507835707758635084528179163472768749902556534589116931285881128782694192033739248478345210788922976501093413648160996969639444638131816929318724727450168461576770913434343844630075415755568615080790326370896122136634720551245911506426801669170062477611462053365447279232441889973867427819024017370663886204218390242140269998839890339662206452922623158389362891925348032099957023660486767081388578155340792050959659550505024457018951718992345282628266627646299236547302339576811188624912258679332699507841271423064174284206785751058731548764811907254365226137741066815099885725259168586884254658625661627406579909002325070429353581871779270916015339513245132645362664138128982326768618931276332308769741412706957267585160582504289217987542956679474461306287070601682350919369578879660823441511054259872632020997728496690278233168119157517408190536991270184122171634161278078948929379826031487943592424985133025565893398869097078388568130221399623797453908785513459442270554051594367110905212480610530462627463083610001143171264253886490709147149130070043678592367934859131580951794337509368353503980337658918370720676662709709984113186228011846892493848305015245572496057784093059915168980450374741726332836471151758771314263600128954916953174564836688280989197616638095135217792736397)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [766338392143570285450205850379806805315713897043148533,20609404267112320910197603803021047,231611567206080701607703591437681874072699587876848733055279214110492643081997,3783299521305122719464814526223,9817805478960702360943495173947155,93547389989941900461856670846925786763347750797079,8609089558895063931674404811368788865408483096,6277844108440216986836721633115434656795342141866114432793,51428246220553437903420528798512003638128181643454525147234075,3644649027093734699704593596190,44215688136759866504015519852659247856565772500768,1881896165367455693405659709222,85080734004733910303086432145050844968,280503998127444381971791659,36602375933722696138541,766338392143570285450205850379806805513909664042794799,307104351286022946472640304,766338393793966996246985541233633456578868233329524531,36454819997761696743222,85080896313541645322899304354017492799,309520579377813059704209217,206050785818193516270662015737561562948,17243083780461897717517794730879787786365905335511473067193908509211541074653930405703,766338393749251162998784047658477498864964791783210825,2535599838342042629388156321612,180778902095102863249432230046055284557,2297839181978405099142073565006,766338394552077991475195655698324694311415117269253969,766338392143570285450205850388270319286887997440343890,6277862089297447982601608056396234484862092109411969220435,766340952224838821563929086286085229682217620923268951,253907698650631608804507435111357595481,766338393972394738565169457997412604542544879103590234,304682366927719370751426396,231611567206080701607703591437681874312278312852505194377537657461064910159710,28272896387461023145471629814170150675545290728567114125382488023071801183,9913357924338237352753493541463425937074508354894728741883666041430318104454417517820578894954347,766338392143570285450205850383433582774515988361002861,6277844108440127778408086326380701992970001393409364672366,19067723256158593172742146413215599,6277844127074496667276924861682070629091257529886475894643,11419359170837728704683585500971858923354767235,6277844127074496667276925023951265487352142894090810113926,766340221473916705620222375801932325718746817535754165,93547167118606850176489759171061414115717163073462,28272896387461023145471629814170150672885536375541866257377396225464680375,93547390316616960958446714067733722503779280830423,51428099032124324986512474113757758189900795667858721867186142,6277844125980333068195742660740846686756295636467668369376,51428099059071857774041894671655034625829828976312489050947553,51428099047101795059469811320802766702944293464640803598843874,51428221700628803669410417517898797914103973095773620364197861,6277844121593865527286039080687447363042750073098066542568,29856974723799011426673701659525097,51428099059072955015443269710314044484582536414269514465492970,309522645683363088961093611,766340221473726144171595481642874655453549994112204798,20284846164660239679069400882593791]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 73044167173933167324950277185586535850192496154154262198356324056395514075125355973623398797193362357642362724492387019961113663635927454936288767012379406541740725328016064616717323941912806437085967655209865559758141983203488731451332883455215332691858740960530361200995445348345295277450292325680698984523032251643624268440530361550481989401730050699252092636988675574463955249209903756188758839264883118772137063043347199816577251371796727490979077312963948577318611627385390044565031924983441727157758425210140909101051220132013665595005422598076440130070184726959192852923888936807842408900457440666985051933295099334239921566632292551972456575043621676849106811880565758099444615719663839218615431033760797296621536746914907000018456374307430142181527719783926997071329908591383847571550807954129433097274123603700720707738269443509581038933561617228784854859376873379518383760428318816878641805753303709715499446856335739229087201530532893096792147062511484207121348097895880962847086012487668881130459602601927318262739700729478132136587412513748823259959769797217597942499233024651799653431292962213702745179212623434566710959670862218143787141157355432894660737133233074543519781862355598704262499413562336296481358439292313975063188650882652157585814410485836769186906642600017867445591051639519778385484922276330077024150059289595253498809866025503520648961782865200120045929428329010202182818061729807762246152410271419337789551477320447451737545042874225537640308930680544635251289863079917608925983830543233551186617391420625059759721372387459926977837537528884691208216152167950032287119328721754487683793590626676528567018830378726430830829483581890640765048732512733583407264091867236734235527946206713535004673535367469499091205280924528033029390103726523498562509518971421519571710299932754780595096350360732388300468308918996013144247427050721347608109152036776598328503443749212433231510519170946065959663612741489042139948151664495852821491097307547233676880839231219703248974379043172791334576844285255913273642594219931285240527829253077285523861376882820574884980675178566463742439175091187375098482170720256876341675304668081699542180885941016431885160066564468279002494244767683502473003781466365422686860763612325187684695439491028437003514526304290143968053262453824850462667912496998073818527909716921740254585564888200730636486898605674473191394094413223814749807573621456139638049167135267721537770794889686889480261492535027030836301320531654929200533512815416956610958425519792470075348290127141375500947354065061893490762857945794856937223372624793395996835453711733420993171653096587874512764525587321711811546581506714734116750511340490839272975867641783413171653718424195204866887410968900290135376149578206829353870729139077617706003103107274537759888826909866236599362078891311221341154460689231118062734414491730831144497185973876432647210034569333903211980128944997551080329372680676414913256574289039955373698550797507307262836581297827712379853309239961042051817)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [766340221473726144171595481642874655453549997601865756,6277844127074496667276925023951265487352142913882019414046,6277859094315039472314449233729793520448899072647862501409,766340221474003839174207726708871040857139331519266850,1450518827664266193875509722037882967023633013085469345889781528897285069040116891212565102630,766340221473862260441515025647778185781557723347173416,766340221473835037852161350570701115812963181890256937,3644650234838872595242509942827,3644650234838872560057064112173,34805427035030336991898036299481134,257528946850093461889007663,51428099017158548220244028231351896755911717881845446855770160,3451281297297488176937454811300067221135780874667900486632483305177138,421298986486509787223810401770027736955051376302233946122128343091,1938474340558784110688535874320283033813046,766340952224838821563929086286085229682217619042418743,295005647258146966304604216,84416120145490741490026515558602424377,3070233958939589835101693493307,766338393749251162998784067466729414433929443422322748,51428246220538821236677728903447959438379265471592719637692478,277154422952948692408208216586257219649,3451281297297488176937454811300075861685868955724189550046832076734530,3783299521304600310704133357635,26861594252739836362820,421298987663556159461930753286332910873916505082708662891283103816,421298987663598077156658512726686183622923569493922446162630590539,168826073685750902934283908933259870288,2179007819572186593367645798481,69124399585317286805828675893178712146,6277844127074496667276925023951265485728613165841677434965,32174923050122514120797,20771713103859051582579305629991014,307104349664727077663752297,766338394418273518954702741904549637340241388831064200,37488324131594597613713,4543804501661414830697761873641635,73112083572673243645525642276173037779,83086567264679597844980030794787242241,5397422868256576222942592220829287417857196294,231612340943157296680941980790783978683175532371553758946017197139155538034967,658863766021016652439493928324951664541986,766340952224740815589552212659764097854063518213292332,10170087252353705576895803241426407393648754992,309522645683349901532938545,83084620153357647284619331858663784756,51428270740474417446689682923043090662587555944013638391382389,51428270740484649251621445341766895492411427747970826592731514,51428270740474417446689682922880821454428454729734292472480241,302259497341767511475601906,421300393906005338742963388892169088834182985023235619093368095230,3451281302721320933059787152741450176003702146269776565312528911778303]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2584715790958479292362917664188118177273791343222083462488890271060176532646632316966058142018018999302694570357660495491895355483292469368758839695571716422704039905703239262698099981235476894902395824640917335621166534319504233331705976167177809556478779667534462515159032186301612320487972596876671477152524384109365455578387499523712527692508274691822366271045884568787562917622074163948237623951226301300731177330316030893401870919626585488558693885769243327932983265283316949929325061873874726471732476684258538249143050194973047896042561360805010980183153002069292571167451447252255788551372574763753000849685755683291015617173183163031891108545094594669700342428377274793297680213107336081143971610918355032494168717965134293634995304828734662826106683572953510994079260266723831782245067031811503820774296343378774985242035897282419921865551464073204168917024005351768930325407051271874777874259071007532524785125767174288257248589789789272056309713584899711121403095478610692718501769790370653330790352013469415022649520535159909670715142123687216951612108309351341457112666581899309420991658718026677100956629618547910855643567575020246926076633247701684259593517554517855197965571781276154068297244272027957656572784822767723351858912707590316503214268653679657713961446634634325367815774292207270086465450227632508875880867837735385506010239512298735622702906122750147602860089378070572524009067577796791294250060214032888266758580831631136039416643545842006606433339104474334983324057380228598215796620669152867722044736435822233515788819563831362822589329582639021380035048795045509720803932352304983911844437583301102130327381787074255412014675505888424414209804421780601261060565707901966598316782445047093001389653288552222657925401069382349598705401065704457350688986304280685759364379885651379476417693548294927070881828158011084929836104487413498286403329598084180459972533844791373763861243223157891387345231356535307442409017533349835638342877012639894334652320238981995496158777154648313893472593837502178710541570619153819591814953317381402915439065066651274434786252304908543689724275295764652353323338935827935107685299626188323131899850990032084218541874905110384827736908762675043089609444097524513817624397835556025625151714288462125895482472227932147784737968414997467090142798901810097557007505205391659953925129853786525305862765497144739544813431796933177618459937103864473695552691129179570936669119383400455508047802173885065859515666982108184512347014418093256502611866657533204775615997712555312461583193271944773734879737282871536316863926581806937804223938715618831394292852725042575058413568447429383027007645887207885027169390024152189468940881814519326258909311229294558861068809221540541632885437655897039661179254972903234953441277831631758498754312391732484328621762208843135695614381807223923115615196460154899724515572844970530052659416648351268182876735653673333298012750024467200058750660131087043396585722084898253605317587876673400826458595606)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6277865080624318535972861684921975275198785977750768140859,18256308061204515852244760405066302,11419370055889275138156149958136634260629340740,6277844123422170001315451431134047618506238044890304692828,766338394418273518954702741904549637340250184924086877,766338392143570285450368119583128432508150638972387939,421300393955114050316255807986472900671677048775319555349505983077,170161305839356538904511919130093044326,6277844121960668342219769715606251920987796100448520061543,22888965248492922829877480897585639614276968129817238395922897719641040597430945235576,421300394004153913105710537597103736655367533339736788627967787656,5397346629054595298008397095974932881670292105,15416493386689754228425211498807946,31437053287174132056715,1241472378270453909342583437268289255293580,51428270746473881667933039402106947704822334942742015922487961,2535609505025620475031505650330,6277844120132363889955136000214554375357215314036609401504,51428099044096946488735659454826790063023081909026424874222243,1897361958552213107570307821057495395844899282535501821284974088838058775472489124,766340221473726144171595481642876278875211646887608997,167502525477797944032098395521333772966,51428099059074416650912307686455278046503486117724728204280487,275667556979220712499298984,6277844127074496667276925023951265485728739266631243809449,51428099044106811758592114240708403781231448996532364509004462,6277844121594757584317234516674993570600121592996918280879,6277844120132363889955136000214554375357179285239590437555,421298987491937610972423976974433411789500921063702389196458607310,28272896412144595915145129402422351516099954533632331067697927265313440468,6277862087468117826742886666764966576586327313326951711446,421298987786233639752473222388965930316139284540109683344533177062,844453768101961397350249606044422954434934087021584303991766177850323287512629934894060450821077470069500,28272977357814422146390778058582083008948192096738298072959196959148917526,231612230515136754572246243735003196096933157139598291366686406254893751780131,421298986486509787223810401781995819568802639019771667607006364503,5709649634588562179467649558485747046904546151,421300193038797708546977908292145773901763436192707120590759052239,343786037819669916186871833374356396671751209129767974093642118358429208593365,6277844115747858977962427245603504713059254736768412238806,41966069079668000481364408160075916668544519287079768302612614837563212798,3763492480381156506317173474303]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 246111463888524935186795881701641588885484852147253650202456238914850836988938198921119414838083970261231096993724193883437579602867959741157979386603545122953712628375728659259912831238795369486316534692903560628806375512038116939817255660707477112922035611462038281317413715374980169152935039672166241598975253645544332135929415537425971542842910539812120011482108739521462609976082852032738821308472394819440185046721701395195753512083889911514275674189546268756904545006259365449168182985879168435187467793956255796366905910260848427438760942521760763084063110943621768284900246826591784473500448408043468955529800061900342405121890972341052152699206514418454503160823736588788857876831508944287539624618005755428584721484921352370740097770716898227176262194816473406550020073671619408954660838151673933442152416897684421449802838253082275960635259450250107183919411223351896605825297566357590514331893025612211755158706813294239220319752622911672837636732540972127749649231053179977078404066341843773688334613664602986286328814095265365018727576060653613472947475524154118117663865561880361671007594949576844070401217552620376827527692066525756849811369976234547652826826381062733295109583149929185814324990315981884391164813285563382907658881162853995887176725275255717976181499737279125185095397292527649974284364449057137591066994942388105364560166474345519247543451324977940521535094252097635796849530071491287349622062196285320446225902422017691724638638803747582236794617078708635066298686625572344126436256471393710543612151258871293257699906900182914603423004584579213671232053905855491772011950589949005204196985114048400607780455149332934141374692453224382318182705342431471053720758738775874258802302896369089967211901039187616082085089203985515710022394482884377797359692368698188187952610978080193058502897582652404383092635632552852320657023707314562176185322523967981058442989756189665074287985202837108136007061430031026081877851915531065600891336666575224646512653623912860960816073588925709187125846899823096494333316590561080066004210218862969954686204095408943923916484884836673598257439858722390627531349821417944108620884627893115543716162063028914772641911496393009832688117852591315416909979143020646384896182128046491301199983306800798528366344796463635453216562634703526826889978706562000380320557361846934444619477266569152677583955672058415064039217410227037341666658734724465357072582997223848199246836258471490858979736900044998511896796007911575589773233948497752461729589487660985290834397225840457760640208055312166026357364021209621412306444004771638602718937656152312542803126109906325181597875538281469276740270062228000032871722902806834882442196939090498817459734676779465466734117120084356828017535516659977718888037077963675827856476679814583568228639250745323217955181343895998632507467936464438683859781157326877637570169095699346894192783074096094936988480)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [459410703171459715525690369,2456335406429479998278134056066,618761141798994010671505090369137928479735513776066581092569531565,17000250174367509802206121924121168494811520393731567422668504637689303242986044048664,51428172660766013411761404326073449515736651949528495892612377,421300193038654023570863955177045683719202943924113470532023633368,231612230569147161102444614873140305608799675597206870027677310412896066782683,1897367392380000293455841277719998472097162297193548930153536512482246447946778111]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 25596640552393608199200273504009562109298350500692536952542858953109263450233586053502514226718024537122459850221317452899581074784785239820804544820731568633545015602386370536349000914656161756099908389293030983380761044692951917399660642350978064170091203889750268495242564716033978175287943611602770723885516418625245858021633761784240409669156268501773996737878066490690451446771385221519536379087146940975939176252663431928448760139888070860607600921218940860712072074252089537545898077475125143072219054221287230266505227235819251291185060186291455208288606126162405502923425957730388392562552072261116687860119179926113618244303629322866402374629271097051979894349629245598081914068091063825101548756876650731055419495151667561057938430883734588497532641406116987238331376308403174630677544018027756819078001975568083425969427588704137943705085100284759104012337108730393511016182833376141225773335082868613044122200183258822134352975372063559789377417545375167313687917289593021895934722860930666798515107635314221190315266856334421303458004255352144797539456859846144638317243996076823469999979445551887883093029831766042158764047299538137586219928681465238627192883450263059043606047468775805350047222747906262201627237893118810771167040047065800182353986266961171090155245754254391542407790319426918625673088541556653054608024814569025559718624670110555363975598771396129509973563568597752359253923518826601051015929853832905301813738097897674415899608770523341946703371427695187731422595938281936072963253660992634719986868873577483980987930481281790401472921073593120211228412368664122590585652509285602000093079798246297513428067874922546801074378249308790598105322683007217694006519244507704814892279512416972102359893092857984461697907240994866341556227696146944286538839647194064787098655537620870426579139695026709598961382065395119321540182792720430938410618282437067507884409475572812105302027922007133266438234312210847083599461164574348857704356528301760032070337374338197435207560074095391249021404672502595413005179770146420543647357388823617181069201368419025417037326191882057074041936332847388787769011672808200831835643810258246976357130564653695203774126116560917945405906727760864386381887531683483199429178652071732055726287731756726520533744471097572090500242722181528695771321849343130937958850462769954633973811301727347207869793275184997614365913389462629805617427570694977200233674385683441236044063825727605239568492747779944109002001834491947165110156525932085780491652618723249823422354574476542197002374956549999165724527571478560980097243896088119742935609828101079821722144267632952056965694950559237768831052725555831086719384674724242001126907300316039174557617278100492258442540954311376339934948308846451503024289122842833854372)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [18821502255395302587639857530173896902398124154808667282659807205762422979197447915051,15543189210600057895261215720277326420388610222531643953125561611055915672557640369708,421300193038654023570863944287343461972490508596407732825375033015,10385792183277394244725372342650744,206050947938763016115195597793511917442,766340587027840890291611612163734530845095380186384287,766338393749251162998784067466729414433920647329302435,4543804501660824354739020026660786,11240925941465242085574642484293871073802110904,658863766021016652439493640068185622988730,284126052769405849327617979,37193104124863022024637,1257898209957602933970867898305,12533710338428981771783705806350588877701072835,3763492480381408793662777608133,206044457567726115355248338363164182470,25151356591633120091309050243631048,1361257753439571293694684914291289806030793,6277844123421991551797720220268792009448107106731925784522,766338392143570285450205850374970216197181278870325195,33059411727627567548365,277152800152191964793673475789429557198,10304702158945668765400359257491408,307104350097136416519604177,299840464570199673311905747,299844892221182308707518421,766338393035627316645804107129334071418366051632367574,307092839076423912867743704,6277844127074496667276924861682081511047037539445504362458,3451281303524961594689859270064567356716766076936565029339094393538529,28558900489821015503961362915051491,4209147265975529168691776636901,766338392143570285450205850388269286251132888664131567,3451284599354694210450414368302327984376009303881770725822112096733169,20446580490833971136570384234530802,696981374021673524558879597248357961189365,380875691403497760033484414509951742259449584884588136858451291896079981889526,220047818034239253649508343,21614088787972769748909910721583664285651259255801410554124442109976863820907660920831]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 7988449313359408551987578555202524949943377466005662471170145835469870902783377682617883516873860599895204285298449166293865531304207054216911504329446768076856563143834876685124345326229232101714131070210440062509637619379799313449745650004983811649085950807725716609602835519362972730012572964958248035153787415498982488314087196655225933753055635686896948425346820613065710352882279385217406926553051244932891527042065099931948718916155002318346718906623339417862613834426327977700736928654928727033356520905496710377402517378246495408294235640114084938736966298107355227618666601495566670343541766038913062306499118001444922230486043695578162145357740397473480474859003619303240093077717112990615249822580232207966096788992799277364001387141376463569212981116534804712329635621377684419442118547722308723543079235136466592748357194138922177625269649121003022580706638078989361993478948637827724730288799422127296450793166981569408573776235767284815245823017859468030244861990925302377401469890482367997909135683403891955155312608742683462249559668888546255305142211663436830311258042205511156801577981431838691637299826690692602386118717556200343965835154143577340093609350866582277787424665152523871272455427134042048577939684209126562151884212597944831691741010307871706479969515428724760826375586358354538373387802381779778758376892722895210360969568277007879297331890328964438513992650814070186019625381764465753534033498465774065640942681390332122071077732274994489089268470494909118669239329296379984267142730494070233959166061653470600124325767457134830287122088000501583344554859934704545164362259979567256496472402276038873822760895179337478148584877158629425971864310316040063632679893142342184265659193703793260623230177572935759009864437188441284413193690781607566695039015302562160078439484271521724414658922307068476893776795433958030247931529539157540750925072113890205407789350280922130209432480673229703550067420328420573011436007287997165225715878009589790750868813873225984378861442372247234223270264392639763143617462849698152356582204566584335827155015143509316256811697666141591317846369578746735769619586189892848596249142509640397469180104505126954384000465164487310625019996525960822536187804041924178489613510920153389367499541662283037290774305401717834123613957202718566897353512110651707924745564099151504367099028287792537312852145095966234103925397957570366083180957514353014848167634738271128953844733437038821633932960073556912210005089505185247053391001382595085313724093520967637840410940314400128952311095187114654312308979830941304786507229773161259698746931128469221041494597834589756526634863561053434442828946560447148012279512667657613470051780216936127182582230923444241876556724169250615293545480894839484175765043822360429141881409428205449210993502561083328265842176386628932245566787622469260756733836992419316857606520851384622349263146776528687101)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [33832327020623619624570008632215649,6277844108440127778408086326271723368466649790253846448296,6277844123421634630980863164429599611495475294984302119084,51428098936341526760719043186440946800411427058132230172199087,264782796915679820830591153,421298987369242184904927074874838332905124317852272981819394508985,6277844127074496667276924861682064585052545363281111238845,93547167205719136108250005817685115448871104628926,51428098936341526760729932887039734271982765263312002422360453,51428098936341526760719043184817957834472449365778155894163967]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 501748040439308621881123417993844474635915509776605623616709981059888735850826031023760106321791226530195213385649561397763775983565787664527885452800585827998569309407221537842318677823933402306201439368613452584771579750918538847014341755681731338172724693192130371634354961773735272930926198269301623317846836418803691304805069348334522888514576010735359703358585253010030288463216572073237829606686541157135963431379401922849806529138361290622855231371706883859528438915972737213640464368257959554453368628162138075734756819192384983076034921915556125960257826382616615321188067596817331314210050013205662713089288194268168248784321446993222062025576886898989424049084538053316889043496120370154733650655587771669500765510221910344442685460857085207302767364457274774639411767555787280654690023633568271923251155383995790017760721111342150589943911081761164040427117413369882453782805326605567921627491052530430385625279215383267619408435571954614636835166191606372060208243284926078114458824163048180386046661976953780451743070450005790688758296539783548371414050672579586046379133432704819797102013132348402188973980923359298953285391004879392435813126542890571071021623823146479368055267613817554502389219281659565116393870449891886080202862642276899595111810050612103242846204262014630413780791428665219953764299273083842964251085234071856384180430886968257440256745443828857372064742780219438704240053861490109555912554026499315396862587839199399346300337692908732510564120996631432999371974321819071114576246290632337104704712280058889025486528413841816572858880341042778284638026350797222585227383120727760479426509130790943065005885574087414527689581536430740118637366273665365503643245846684992405444240727960533831013790056080951312379528992011462696484258925017848306092158105802370577791447111807146166998413539192990589432639131980619471509915179744250830617305705784893310102878736314730805205878546644120550888044147402534683645222285365040011720743237194277247030880764247417770911834587022105824144300693569853589477565775229443470993821554273511508396070200780642262200534850703912617746612045671133541364045239552769071908656136080767483135773805460601466007802106571126628468752175669633893808104181755583291927696584889335801173926286363612900746704503535919155646261610113371999299207626086520325378978128333455671448492821501497456810672047066922153775972526826549987901838229579036906374456192033998482228434159263581834098325418351851906468270719218279240568703145356506903009479528283707335571433484841816630619596950572204989860938535544664904250914447305356896467515339640878049272432320758622679488578120233706629808419614442578098294823496967130763359915444127320487413313391900571955120685565882199852341867074250390841334099769093783972)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [6277844121593865527286038918418244043924530888784012003851,51428099059074416650885071804415987018629562333174941387410098,421298987491874754710094857930362452157954687318107481227757701811,380875691403497760033484414509952232973865213219451004969779218376294871681852,93547167009713169610620831344600370056418703657790,51428148140824205908999221275073443090826517487305732604644159,8544958609522701427473909926692087777957223295418914374356756788094518983309516838523097666177856,421298986486509787223899610210630558277191512730491296384372067138,10385831779224763902526348621040451,766338392143570285450205850395522840376066179257551686,766340221473726144171595481642876278875202850794588999,236630168525242201011784164345737694024,2179007819572186580172700568393,1911609144309518004045992217418,299847992139132936864189259,37192905966452840254284,214005550966275606895315789,36602538098514862852942,766338394195489320116371394863322758918058006923496271,167502525418376822147102688461461048144,37192905946661630954321,20365995600444510191090191786625874,51428197180688455884024481722223518239591626013365108678773587,421300193038776744767358229349495876507695507416124772856140188500,37192905966481296640854,1372174041925074999341590952521887437474647,6277865080624764550878161606559748133935782574171601914712,164844069446611613178221938290722392922,167502525398566148541980957292096834395,6277865080624898496908811271402675522818610866546634279772,4129911850349087022102288157533,401540879469054275331409203323181788549521389615280930400706022242,28272896471390594439252322720615733185431838041954555765046920780720196455,2003750079280363104844878359483051972807528,3451287890364789787709877443484161866313689246478683840247543664921451,51428270740484284277761648441358565100280762532485565261892460,3451281307542895300373068100951919811618305784061353736300868908436338,3451281307542723544124450480688946059583838449672870624262036649298807,15543189164459729777215961670103002284223362645552414004530899950724978717337957452679,265995560126475728210283400,421298986560084539327737757661629479798681048617036532644884302733,2773092081736095763897082104719,766338393704649672601722801375405028689437820456881040,6277859094315039510426074328874901428346855105005902187409,29856974740725743968921741038111634,696981373372537377202736574239068621425562,499305107032317927720143774,2297546662035559397905256046163805774218521011668059797518717641348781877802781599,421298987369242184904927091209056802496980683702390437879375285153,3451281304529494031780959026068497752941840779369592556649677324110754,275659882106515650929118116,3451292826878510767236780055440417637613781139397226482300636352039847,75109819798906501370605069948630649768,277154422952952320513886767148967283625,93547345715126563897200430996297177207044993665962,170161711121076042592504448552023018412,766338392143570285450205850379806805441852070004870061,1219692976423306938193163546819036495793071,1687968037422641285289263232922106607750065,206045106664269075961648806786610547634,51428148140842840188690551179225404955047181697846580123945911,2079954714274128687559286910703878406130618,267797479257705846512874005109703225840658385616478854605630566096760965581761,3451281303524495701079293675160947985325070555460315110729101170068420,421300193161418292211485681237999230156757677040486798971115064298,80427705813112384330992875984885959659,56672094623671483060813444422437358568624433450229290691718796709881188694914181365326730994595591987838873029631]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 222573979448181010038779872805614333899393375598558346564088727418010843333910769233488576486296282121424910398426124896741191458378152992109349574036851926738316446421157628850453158617267075272937408746230385055447043761383231750828165366940889648408417892856079626193808490005428282190796812594674699673750291779938909630569641935995064094683719953586784936059119850288235507086177898864775116663227339678777525426153404040693656330333434273383799206653471185652154872894348224534381796673543490841434459030579605477649834833131395341233928032153856321212305483066343065648326757038029023074040277890932268503782287455532996909476990107565784262179984249260964067416419245754112008882472479192686549314168182860509936755267773981482338713078282698793582526636565346996550765108692920178038150087119836021176566677452600004124158149519316447133538837732427875069289545819898571408358653891982562214073298318055903672537579273074775021936816299665152181325771944180284226438075093956539324064236844628016090182185044444557721498088998219449067953783702146815845084606648993202600559551414685967369197919603788870126101564391047478740706019238075600528712389536623396004726948866581859945914221008959516596870206686138173466447495202866153606128423364364753218225106062779898776071707767345752057890469529921479005889136947649993564831500702347499371415294043254894411139932675099133211898268500646656956870030557198107603423444908682480844927835994602318530720620666619543764376248479607166956326141861839099586835066543420072466504309624521929649955364562727345108511265765157736864479689385897900581182262825446106270956979592512060871984446869296026236994219766765384884852432716707645727286775715771491012180261629614376038837352403805860044080137015480232674195786713267661023737498275169253539192568071819668852707320598282396363316228994754949716084873592110882744047458896014479891693292310002852954978509723642932113924368194241812609579042222075609004057387896028719408277209259032976916379281439966449875577800096128323328071144072092292515673214374718264240386251770868683372017110688348740541446741264788813771628582473270769777229889919003669683510047722769666625916454736543027325231733494512510123921092715199420005019618933974772057626303209073202235029473529632945592200009630049171561651067828782383161392758541048757022842812889081436299573353708570489984600566706304816346532238766093837637350531265322730477166305796940951849930256564863853384114211701357234652281553671410307621121678670242596125087731618625771130630023614515860474149273075257563883587485526951480103733135462848918363411798924179680058449076692649860332444756423248255117079132473164921364711860705668932575292063378719815415089577986268318735772671975805565652190413096004104742323944265577457150055967131410223068070196620119934712352710788482760539362403629341047061707732888691376948183580698211662601011737038131806991356924709134593091202068101444626459669221321947403786882908786337044937390437423013741095762587918395516740306120)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [93547434918107358019692997139170267829093084777544,4248712981639218249496684776522,696978713942792053010979411159814033165392,304685908990675565065718867,51428099065049033872303055055050419632233860643542205763832917,5709682301697815305945095982120036869661150298,430395450176852902573919325,51428099059074415401907223751761891087585266487344613178264670,51428197180681513528234260107033846362910843541934029416090748,25680462072491843964037,36602375751213969362056,6277859094314147246479273457584297328165916897367387720856,6277844108440127778408086326380701988099340188478436986010,51428221700610167382455995169895525057615567051146745521523869,147223221166461305807770361413129071627114970719540594150006296954124342237001622779153566,231612009659321131800244424417653214142577811904667604295263243633251614903459,766338393704649672601722801375405028635403424511118501,421298987540998433522547337848590367372461124187024249910003059878,10385792165137308664375173450353832,766340221473922171406146701477639830951355695335558313,231611567206080701607703591437681874312278312852505195587201508983624631110826,11062498233711448862877260411290284507262405804,3451287890364397388021239017610395234665683837550687657037385819933877,3451281297297488176937454811300067217241221485687028364168577373752503,103082735364008959637481641362844598930044861327990248768790058583487631500686041456460896288197561540,22888965248492922829877480897585639614276968124367399475593182284802630065773410471112,6277865080623471080432063147911503979976673417634971405534,28272990837788759273335654195312054082510883738923259756647004223903091941,28272990837788558406080121821527611329936153188014387721944174339057044715,3451292826878093910487443678522220977539954428092747235590505920023807,421300393905978400344694897260945614039897773156885972899394243905,28272990837778113186189800133190512730251534461741523164652407444162268503,26045802198359732570121606496173857833916500641959233826133535918289392800575586520408,38771990606157938083902164962357148293474906205736398382419290,4169528349015010446201356799330,3451292827682028715470159071228126989251969020461360692185189338402165,3451292827682028715470159071228126989251969021670286511830607254769034,421300393905909555944648387032605004855494266784990499954827742623,315254382410359916490956800822750617751969103566152607819718283605380858584494991909856008327546569235294963460951540,62684877509171500635285681645781840009078703913793410746959036392967979816828517375243020982254775709058300956159]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 57728383292294161340827439781664869531626450056749451180372118502596775214064796391683633747645891211676774514234151204133642943987967913343693482517697425032648221431739393013191182033273788132722515609335965976632184091668139583550815379821530430628227337275772069677365149262197850420740364665276820151285486058110845840417982755896711711919494112976951439632955076561829359335141478207107270217505758967384040958648601734800727222447861988314531376422693302939154348490569220136774515136472392994830640475826111414881714726043196730324839713170000508197713775656562546117522530344462140423736760561621484382411248038528906201651987231082533408878484856347738108355331106358411546413627795779102743344773825392997955416337709618160141263017987606086987835619888769098522900012066548980191892823482517842680804517128348357540102314494075983368044473957375733731135408233393270369058397187022020794209333904543585228876548217793928045042315441970368273195940707113262813146433437845669503226173830936951315749543241191233970236011334760025999084767485908197832931860594610903486510287667141589683372250979142573925322268246323598117162073221660858910305542287880213676556428922131686970961140135345888930063171347160620517034958172884212113576320831216877065413734820750749495679609941539678271471318210371109778031118789639389018721750969482363833915094803331892849158624961068519412612682941324226246688682522083073295079777232453902902730010828231995438493095932719961889511906757185965913797981035940319108324138197513004485930821500200647936366693797842510456852054486570266501335064253938652493511744431556299693380177132696758247487816651437671086634474021332229983027942072403364446807073920813415831128996849669970336132344432037021108213032242871751204906506267261608220051237265661332376092103608155989115116812049554603190493117783590610176805340088438466453449108044467879928754002609385875548181502263771825752338112824788359246695755558858005966810201391792236297639073167545973341591324152099637644945504707823720941703607690730119002256857841587325281746866572813721577057954093074105713839425122558029242139580076489307823584971578487191414083882221862399491824308694193005252298714205132527699559538591811950718379940476047062829235810036230389472560125687026604866344181463373454427367326236566562556439209224869394063909387953636726793812447457978865608471613998391245196934150028176117290053208138904574790602728188116632132808735862958547598356693366510152928048774434936303950327848190355175359919934087056690433656449545759900178203910192770153591663852720519828268055762822795208978479287858954272203717394530102055719288734705555992955354987660718597996297786040503039338615159538317921902179618369754579931702966329129693410773111037063584392847747650167988381637556696830366470574426777271044984817318816582679601714988635694109888522834631201560296161734282476263464120275732940956)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93547479519597755080939280210606813097214029877067,766340952224544809623054583485291013613074224078180257,70000300929209970093866270119461583075380872221332455969454440908880725885652589693025651749154607033,28272950397858112460230108132667909430043451856225595007697879776755535807,573443560673227303806395201760183450756927172527499256189305650820419537686175297308537649137255252807635,1043089252365915116480707986016493317460258798093502914876433296764175223909951418418804543451,1043089252608896941883147857649975050605182337178139555638971105700894572934617394109073379327]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 700155570466823343821941952650203772509794928250565271868080917812947175475345211663771150112563536783855537732100551865301088037534300727602834185862533447367934865793576281927266797927395351070048274093496620480316054769116787861173146071059961097311273859391961999409836812129195967909170515898625494519626822112963278405278291616714983021274283366278369353995985452620481467725232832897264554481521589378717078260174912639483862531942036547119442214706894055273628902046413166604135204476439982349376999958146692502519208334078355388337421500119303733466168143415448313505732865911251180696683725484973632652132271219776975629914384371083688222639230850089916819568829707638049916706518410596098076357558152045479462570047170957711374940870627854590946694594553649834670921007358822924536845018813975183344116211268154952830041125975928968170061745202979170771989855221942364232149004040013719674335556569571173568029114981037194477879164700125431369846932916027309698899733596411888106898919602342226875116417589782343040158835300214126870356402299206104353139921053316156777108111827836175970500028542469497425257031421689081711877314895618189480403381585449610425446003101298926895282483627086614643990299802277020841311516190774899764408979340649502648906329659465753492209912931079063994329121873204446016835699888927186287261804312871650260916039548090877344159047697402920020726600129631606269290687717110421994637868563632150149280219669177916381414868601004668740894252344167030765017925651413879121455876037607208977428105328830101477449320037124842045177087722448330661280333673798607668596761359982220139690621035026882844927435704595777966727553321636131966913164364426956175043739088809851865080612698064324998365307266864596009598942410034558563034045762110414975037310720827129497658036828518284538437083096365243113996893440207519623494598053989828051732880219427859277189812770639292704727674809443380390035697427803541391172765130845349189832981802769709456765073308594942669488068705894113092896433593581098334960081207212236454556274409950325431364038518763669329813266930326530755862235479503260644094511443916687376349751940766640719859642231433635097356080393331882567924758500314280717169622099965167014421240181249133647753548810442632057964568754464461200509267248930256458298722630429270197481288313849407355963910939211006538284055937984994514370282504527662054819821449540239025229710593134732919722584373273072715471530570232978084541860453110882682190631899110248440605235177821275890354576809692447050469506035662227671234848417592550767190207437928924804155141507392843836023257343717305978155361110276281335851548706737818767362085316738721751149945671361000881386307562630156587043895331407916)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [51428099044106812650649145436306660533176271392332622304465065,12683686115415536630848034151661687496397204724251927509713188182812894358166892041612494449103026,15543218858804865295644686351699981000746307809541035320334334708050837779152987017422,93547167009713169610620831344600388070817213632911,15543189196122181331240553159131965794167090202284040365256909918841642438368252678546,766338393570948650573234196438601765923673676474831326,3451287890363539118680433121663563162035745217545712835787595179151841,1350361405807962814684214410199055008256486,127329805864990134620769665451174891623592699151094607491780593717306412486615133437546993,127330048876489977780564948388365054940778589467559555807733369200138664448629876668060158,3451281297297488176937454811300067221541389447823973340331539093934591]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 73235684730869236563916116227957234340237606464212412903992816568753165395660675466402570917384814064457478222983654217818523355410278810759410109124419517347839909605964454947876741794019847588360553540139391611865043167978696068991321764107125905431213635725265655589120609357518650012539050652465794744685060271149772473484351248882984452204473099636030376699111288386234854596751130421283875829816327736403805885316980069345146137172759367570065094082661514231986959320062127567889956874229511228728460383676040962942325577827615559301468283509321221656739931549948537710721801494561120003994980871535886170932476582279828238907132142214578078112876035663384718502746195603155740543805739241993466992225692560322931903236836035475186546108215806524216746011898257252326588138237071136406933235795139935190063198926766331708871172177253208238829764021900211135743985758763689637553074894733974662386244823042591898190865834209395638649500141545089620464791798583299336264390023983704532190868659735098991095059181581455570895500425745597108215767306761640388066708565458236983950994182944564363066135511003714030453587847056596569359884527952699168191116836523205817637808333581353495910668127348154067147731752538007582752992121812564854100507639033643623096600108473798673511850708961098212710766764862821079328649000807456200151392720043993417862068533323625502662846380518625756685016394911494443168272041669338766143022747235105023752238056720220467170096741461344314384206299814840318751615301806908510630275604352159444297840334050487729343465991495212438591065374377318232859105793174146964223740625742511334735907617165904999554359288717117683157608034512594606407446571444810917581987883827232825871193135275893937531930113161646697077013019997820342814472971951162975986676214032024709594715154636619795146130771625908000722875257645187700114506603229662878303419660591387151837970560801479176323100738147735042455044699912198504534823824856604387031976799841725475598722087815744282264474952994353136020815587480717583171067660133157394992736087069931697950888290771849700889662601218329743399257175438074951314591433599844431099270368629588942211380859772047513245673738076566779466318649039418246495087126963116463392905782882810176843578062979905633674031107238717417830758400108094076909892061615474025135628296913191454061703084910664999299586733008780532594846062397379262006377918594952352193989125125159812993632514072003097491067131288372195159128382576855325442973436884672285352898547204936769165986475789179491344251047446948626587234810171544052853014152407515381257781521193584227815256956166160870263340794370683899039607023780354939151803669185126069807240462511219724490256247807769632051346951492283266499445501009652)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [11419331910365377149733988201245164559425950363,421299791304247721087580613295278759763328207185404067096182936268,1897365583129077767684686648041112930234622348114050365969643260912469636125872893,51428246220538821236677727574138774601185178264669441607750403,15543233682001539268650365724150111254017284088985268440960460567155395268876090463108,57424087052914393536987763836776026588835192223934077604414159080199566975175998362389199458154510420784408482706,3451287890364397331149460384114923599981224324822559680370752645026780,231612009659311250938072100590956168274198822626063051203274583463753172177914,628642202337229334043994279918904351932757938852984927465186841599]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 375715306913911773842274500205381994626441930949938290781702726477885833720054334151085769660487104135488813697437784068777669630874882663147377934587435360637342674329623868708914558971297608870055559676622256794518021657330449325033838967358311076308475730959269452123568109228917819672036128656350413791507114632080406575480870600537748296914580326818854397346254338990148669368231615840098675404469582133439187716397196958136108548736080191763556375075102124947562484758060278856005895883874836441479579458506366296809189691746462383876800325322044023034338385683713854292104378706549042110029445107218970378376456913209804983598786943817514839791667266810687993442499052460603889515779511783125147805156030173121837719699399922057414407181773009926174885057205795071056361737595743424955240536854097265994849684115327551596420106204279141589954267009756370721656937471311831979982430347858386847075034193607186641676749898155855280467488980631125734728786368385910510183011278773666097725189182948420777670163149319886663899454739041209866985789757263379293209054043111864837040195783142289393795169079587393880798805150444174813672400519884240815697990422997038308867611048968071219423537262618423710836036394206437621764928553569937315426630895010313529476181513183978640277185544490873914919998556005701398795314533652045866913018208702830500460704620869121238891712408909430178717289408911323850462845666932554205747330572251576048498961925615915320659461675001626153892089885939599428558014479574079819984897250234624605905955320255223842864235984170089341147066916343429731187605150101586787379531294119703011512724714713939476414314026528782323557902359263273650349871293609865054946343899654250827851566647626683739601471032294473336374729869475548589319946771195037934400330145654331736542702268897210796292753925837508064235281030991898119560610253199557217553896430131396682428630189627927386690598527464080312368856188023772611532516454826136529799854481464463774762012258908954280101289656346891557705122745098211403643111921491483394907671702422344464816344840818802916285948548017565386218463944250174327927956370834721738298195106949693369642028904412176987054867127280078193098020519873766577270424369951593044795770244972515337730623710331998172609055375305568461069589762664792171457818510739614603526357419093039999687771716050397618926954957957784980789801658084408617896863970752065682984484261021675829036774267259593568048451393247363722754581801923752327325804801092520526636412415163338855939293667205654417491323831540413876476593788921151933931226325034383939823189880567374616687787861712902705422910860966579555496765143946907714414326272392804821463177787737674138926522184008705067371255644691972)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [6277862087469723507620435244962250089181711351870353986748,93547167009713169610620831344600856445178460034548,6277859094312764573053710185618429171719106611056039187960,28272963877837673043074147305039226659815031149964696692665376899202864639]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 29463695310673744193633542734422345684268861627789673734007435456980201514825992004670100188515118625710222629207239215583153495543217525915129208765704960961996158335092373830622596355961108274515713946503407643487283184921247178167527542012579270290077677029740964497641303921476358820808146514300656075978036307323657263287790794682978257200292623746283468258823160274744997050362083706744642294715099681536452407775655992427771353451729864140422754903026825425493478991911745971730591495760022644372868811653855230974439418331850007116915148242898630024313854949035667892653069479496702934330744007328288224145967953418311615436313302534478397069321453392871537943756057695233948120740742665821340207530790405639574209147618260595752785276944670423390728588333764615834437854301327430475048092384814050966412773702349415900600155227138023748656838470048754117953400978473072985229925191827361281344849477059684610776286522191673891372900407117482874916977010581895601367272393568673126602714962921802648226303548503317324415831288789876566185207494694507667822238455845348153551630587919714970324166486869570380593689783930812696482392198713581728981913871693492351909048432771633241139683597281597126898925985491335782683964420357726536586604645349925598956345237685162817785629624002263805158945876790553205252031655825651122665878184171301918115585092785948055815523054163469541849180300549587943235410955836865352050980727072700347732891652050278237228685478562617384318367935402917935715262776941571541858342453230172093140937031281112097920086553701473686002503865868798352943653588465401182328245386343050553799239327568085932043189880057968150792178456729528350771925530935209550672594453532977829749645972444782553310318939876937956539030283424133866098472332210319646709141952315161612420270230445480088905975450814582418678616734785475511965481363610080505948547462163541385691279975007017761337511194227844654185160462391666018325654170507281547683719402882456415418762236940012454435953600113758929606862418398913396476338851940067265176787721769154009523229437975331982186593136994793642852778279133021809938340429352354401523222532815805014791824326030900767905891214431759802146293732346560207575709787915879220550060262347746228745404536661954179734743933995287069761584338771359765511602980735939459204104469082448742298673302333333142948899818856020732306172631895855044861162647346146786169271244677076313764068816243960460106168036851333529616066515655750376039110222785102802452289206459351248209373818535231333709406610706756332378861801633172021281926067051790822357591368949411839722083849867386207810167709303293761900549708703648543606156260400913358709121858586619038023611239905262913127533973083691422287606280992168042147635864253)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3451287890364397331149460384114923599980937085254973041625544361760314,11419331910365377149733988201245221734030596062,51428098936341526760719043185710710721570710745209305732732915,766340221473726144171595501451127604148332954472241141,15543189196125604664830074455614315527261685220228243170353585864879177017017557309437,6277844108440127778409415635624967566630165117558880819198,1450518827664266193875509722037882967023668933507425469359474779938309647848432426448283686911]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 15061871022886587842468221518389153492566271779352091609267404981915034790250932299315871957936782965975267395017368199324150325918490118598715296469775484036896920933218812600922367924726079057863210872667338335582640619352191641446121813546832994711360174518958412859943762708795175560772519256878026520212196036811265105095187846140408668019420658605791416151070422902444722212798381117888724432950580769951985318864353254276648104198473796420337178624748853187324747073623323608301074004750208165912371316102462214501001186969822849304981208798580048236695902326733037802814572845976664342075509746651613372439906996663466766308536468143088089468181217195428048886059409542299832996480115540314546073616455493855768916265475423246797731386075287685438628729690860185696456559922886544413609263021937285491399356198198384210077571135998015607953614257355230092928500201112574130474466309871050135610753485844604685180813156806343055801016399761718966402681034812968373034859732216637120128525538792980932900230531899000698310873472151695891101544953539171122541619457676326757829814794239644626590643527245180084285779901889383320612518583711292346594797895572122594459395769751141868307607594309136136653266063171828599190192460546415751148989380684981661332678719902304608754279028482467736347717091452783739973633983451153838493864374479665937759119736178240769310412226357074689044807367617669247717461981419839076079433458335826046425341130020140945759256354174729163380266019439476035434329926041037804637685429518946567504717252318438133157113664889030032770444785203729036360516648539433868042890167351821709035439043660730216209474491563287739507987823120445381661789074358865363969006908374955296763755263146111262713801946382618525905078991378476251440038415886408186953645904134084589791081176849550893694263206242550076801533851533229746587230003861313973583957844086819091686549594383908752367519807263221678008227887369010137010860588625501205937628502534459866988469878780561484927305200779576234025526628138425140830555265393795139922498240838140149304926196700503534721691660377918405834443181406838783938101225755381009939325173623122775597837885810657571508034619043559693313058468750021289169109545443523848791130516212637364012419478361971204211666677750758017948950420987637323679925798166935000439906748653878171134216294807437425430685759170538278713811418092627351564135994322947387125047146368431317762888424257277289023127374886416214895473872687962739708386716463466772422304866690048991127231864292969878080128683743085919024456783405588982707934233866652916824996747873132476848131858383697931738999257403187898114471862051826647295017761341550241297316875056201708913092704860353586609475536614347961979300527951135290759935928971047969337980898160219779170417)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [11419331910365377149733988201245151365286418513,11419331930968816742501822356032122408002214148,93547390316616960958446714067733722591743700719877,11419331910365377149733988201245160161379441002,6277856101157411319364533704471905073598037498359268661630,6277844108440127778408086326440125532854912755870016657836,90623271601784285938171226787235660291250450323889,15543218856993405329000674082460339381232023065681165643164694765130154772092140575172,8544983083300131197505674091989002909538069381784783125640909543739689057790825510596006313449983]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 7864607819360519082983403850940278573420639599907311275613548450551366889244491003964701216274875804346923872038067327056947211691364961552140585599934046548206085835917944409913565101893539363600228762087538646151907952691193758811920745085145834800097764112036548804951992995545361828146813127548782860153731923775614386171863671716660790834245440199693829453187354453904746818652013645246842601021956263875418188056854675582928648591467066101394921486248253095350973077266953231028882252937969574407265759857142620563690473972783568419457448452221115469726496871333943641887166636435078174967325007938217933265786623422111576397438565204560326578661319314761584986003954373092768349279370287475147273868600657629712818776510926705894577315521729383801142164433695673063105433674232366052889062438439007770098117370990480658044201443430187933367910457036877808166251271758316036450463560851518154764586472497605771852535659724949448251023659887726595248897409734421193626634917016772243668537836455844302143303089127687572547800202859219394098405994710289632249616000706022233162546573183941564496335630853818571057151725155322164310699831506833346665130549296033710852378256842714208311872748116700465814648673016384558433286443905961977290393501026087254500588473667074258929777389537713372779143952565907947184617870403674220938687941290986366635484328459271393509304233900751815151137924969953562596723343398593772004647723508817612966039171339721321823697910906118253683907982517547186352048570860695691373704864065198314324671166571630456166734530550926481981650758097575322506185569533153410597103925350008095740027900531189210506816512480702538935335556041891765653469756155656780765475140075253447842898397430344042581695427910284816707993512657111196369019549742497317747555851405413091517885815633871133880682111470195586563653011065004006015667307445773192719376851532249773714144933751559004441163942648423946045026512258034564337602040629573369030042232110911443127738218058284394129899101899774695928944407673539994662668086676672833355509729489540287174920197347339698541903745834841171212689063345997787199735952621715300783487776375197065176459230072767874500800136888872651356933007955233104265208171719020138289265749418105904954304967532693302826727841518135731513456374419355551122618336908271651460909337775414882336992080543791578858297052032713505582031289620373616430990828172246289236560148265385746897430000043286019272745726914877134777577238413536942882405007207410502299180585862269667709912134965010030454851584265901231782894782633810257085273024747559163496227347213737518431714938768833418361561163064231340286170629409920585098597500709314994786828270725394043855682123281144079185670351168818911197269883987743137849)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1393961414839523577848387231597306635442803]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 116 s37 23040 (Replay.Compact.unpack 116 23040 341708447621333491453485848335140355086222452771611455449266079172796812096428801199201063329089014435126076053296570485624276984474179672963800508191764328292429293215007251115826253248354292658668919489905255626699293021760579187612676040133046178373756598295755634430256010777437047239778063891958760837660762084540065398045859687865056840660454939497698302803513163047246573133832668134359190613539236909596077256755249124064015276585756602678030876509226620914596467480629263084790189839619255314635046857104822802286786674349743786412660382886640409081398642724179063141005384396084355163130237739064068759766958516)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461825096185900954528585085890844389314184387350388306507464704 := by
  have h := step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))) 23155
  rw [show get s38 23155 = 116244402085899461825096185900954528585085890844389314184387350388306507464704 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 79 = false := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461825096185900954528585085890844389314184387350388306507464704 : Nat).testBit i → i=58 ∨ i=113 ∨ i=158 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=188 ∨ i=193 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461825096185900954528585085890844389314184387350388306507464704 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461825096185900954528585085890844389314184387350388306507464704 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461825096185900954528585085890844389314184387350388306507464704 : Nat).testBit i.val → i.val=58 ∨ i.val=113 ∨ i.val=158 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=188 ∨ i.val=193 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
