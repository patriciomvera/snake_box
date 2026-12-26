import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 18143082831885)) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)))) (.fork (.fork (.fork (leaf 88520417992841) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 114909770817679))) (.fork (.fork (leaf 88520417976457) (leaf 114908697043081)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46730922074131) (leaf 46730922074117))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436)))) (.fork (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 101715631349911) (leaf 101715094462601))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 101715094446217) (leaf 119307280490633))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))))) (.fork (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 105014166282395)))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 88521357582479)) (.fork (leaf 122606352326807) (leaf 122608365609119))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122606218043535))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))))) (.fork (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671490523280) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 55528357404677)) (.fork (leaf 95119098552483) (leaf 99517145063587))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905424130211) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))))) (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526040113556504708)) (.fork (leaf 8412526040113757855876) (leaf 1368103))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 127004935774371)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 97318121824421) (leaf 101716168335525))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 101716705222823)) (.fork (leaf 128104447402121) (leaf 97318121808009))) (.fork (.fork (leaf 128105521160357) (leaf 128104447385737)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))))) (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 59926672416811))) (.fork (.fork (leaf 59926403964941) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 103915728511147) (leaf 103915460059301))) (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 130304007577765) (leaf 130304812916909)))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 105015240155303))) (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 131404458746023) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622097)) (.fork (leaf 35737416605713) (leaf 97318524526761))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 1466419)))) (.fork (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))))) (.fork (.fork (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 103915996995733))) (.fork (.fork (leaf 99517816152213) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 103915996881045)))) (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 101717107859607))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015642841255) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (.fork (leaf 1515577) (leaf 66524816023577)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 105016045559963) (leaf 138001528627387))) (.fork (.fork (leaf 103916399583387) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026797) (leaf 68723839311931)) (.fork (leaf 68723570860077) (leaf 68723839311917)))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100905971885) (leaf 9298023808194401697948))) (.fork (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244527))))) (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567)))) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 9371810785588751483038))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 125907840344261) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 15503777927))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729796874311))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (.fork (leaf 51132727140427) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 121510062301387))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 53331750395977)) (.fork (leaf 132505178579145) (leaf 132505178579089))))) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 8265082710607389065360)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491)))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311307530389) (leaf 117112149942421)) (.fork (leaf 121510599237829) (leaf 119311307415701))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784))) (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 52232909840411))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (leaf 53332555800609))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 133606166798563)))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 107598678076771388835266596)) (.fork (leaf 128108474425509) (leaf 130307497681061))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 130307766132901) (leaf 134705812644005))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 128108608413863) (leaf 131407143526599))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 135805189808295))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66527500738633)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150634525732254580904)) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 138004616011979))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))))) (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 140203907735727) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (leaf 141303419363561))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 141303419347153))) (.fork (.fork (leaf 141303419347121) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332403))))) (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 136905641320677)))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956185305)) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9372081034554964132026)))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768189) (leaf 141304224653501))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224522429) (.fork (leaf 9335178535360133824700) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 141304358985919) (leaf 141304358887647))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841377))))) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304224751857) (leaf 9482770506747171700960))) (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9482761497348356702400) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3293443)) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3547567)) (.fork (leaf 3244303) (leaf 3457297))) (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3277083))))) (.fork (.fork (.fork (.fork (leaf 3326235) (leaf 3309863)) (.fork (leaf 3391789) (leaf 3457325))) (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3359035) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3293511) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3178845)) (.fork (leaf 3211615) (leaf 3244383))))) (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3178857)) (.fork (leaf 3309929) (leaf 3309933)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 67))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 10201653272)) (.fork (leaf 10469212167) (leaf 10470088732))) (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175)))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 12483354682))) (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16107233392) (leaf 16644104312))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 11275427880) (leaf 11543863340)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12483387450) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 16912572540))))) (.fork (.fork (.fork (.fork (leaf 17046790270) (leaf 85771570872336)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (.fork (leaf 85772107743256) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 116558433779736) (leaf 123155503644696))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 92369446043676) (leaf 94568469331996)))) (.fork (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 102265050841116) (leaf 10469629980))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (leaf 125354795368476))))) (.fork (.fork (.fork (.fork (leaf 131951865233436) (leaf 136349911810076)) (.fork (leaf 138548935098396) (leaf 139648446742556))) (.fork (.fork (leaf 92369580261406) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 116558836432926)))) (.fork (.fork (.fork (leaf 123155906297886) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 102265856147496))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 98967723868206) (leaf 102266258800686)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266661453876) (leaf 12080242740)) (.fork (leaf 116560312827956) (leaf 123157382692916))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426)))) (.fork (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 16107823216) (leaf 17046683727)) (.fork (leaf 123159530176596) (leaf 125358553464916))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [5, 3, 15] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩,⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,81366276542475,46182978195468,81367350284301,151736094461966,81369497767951,310099059052560,327691245096977,362875617185810,433244361363475,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,332092513292315,340888606314524,393665164447773,464033908625438,340889143185439,464034445496352,393666775060513,464035519238178,367281180872739,376077273894948,393669459939365,499222576205862,376077810765863,393669996810280,499223113076777,499224186818602,57720213548,62015180845,62015639598,62013018159,178140481753137,230919187501106,230921334984755,230917037920308,459649822396469,477242008440886,512426380529719,442056560644152,477244156055609,459649820430394,512430675628091,477242006474812,512426378563645,398961164933269543421546559,58794086464,63089053761,55033827394,63089512515,63086891076,34536232497912903700550,178141555494983,204530908565576,239718501879881,459650896138314,486040249208907,459650894303308,486039175204941,521223547293774,450852653797455,521227842523216,521223545458769,21745864787,25503961173,29798928471,21206896729,32174977212080062009434,208931102888027,477245766996060,490440443531357,543217001664606,477245765029983,490439906529376,472846644777057,490439904563298,543216462696547,208932176760932,208931637792869,490441517404262,486042931925095,490440980271208,490440978436201,481642737930346,34536448719079703908459,244119770468460,230925091967085,512434434576495,512434432610416,525628574109809,508035312357490,543222907768947,525628572143732,543220758188149,244120844341366,239722258862199,525630184984696,521231601340537,552018464051322,521231599505531,525629647851644,552019000922237,525629646016638,516831405510783,552017925083264,31947657345,33021399170,31409672323,31408623748,33021464709,31946543238,31945494663,33019236488,26576785545,66311590026,67385331851,65774129292,65773605005,65772556430,67385397391,66311000208,66310475921,66309427346,67384742035,67383169172,60941766805,60940718230,56645750935,302267762492004626020765848,274910391472281,266113224183962,266113223659675,274909317206172,274909316681885,257312835670174,547622564827295,547622564303008,547622563254433,556418657849506,556418656276643,538822176313508,538822175264933,538817880297638,279308438048935,266113761120424,266113760596137,279307900653738,279307900129451,560817778692268,547623101763757,547623101239470,547623100190895,560817240772785,560817239724210,543220758712499,543216463745204,279309511921845,274910926442678,279308974002359,279308972953784,270508584964281,270504289996986,560818852565179,556420268658876,556420268134589,556420267086014,560818315169983,560818314645696,560818313597121,552017925607618,552013630640323,379611858025047785011482821,3723878398533908715133967536327,35421892403824187412682,295012731564574974149791948,2525699939344351588941450088654,27451673835331179581651,295005647204103767823323350,311907879299243541086212312,23909610725211147210969,4026765531,10469216476,36780085470,38390698208,40538181858,44833149156,4026896614,7248122088,37853958378,38390829292,41612054766,45907022064,129756063437041,129756062912754,402469848453363,411265941475572,398071264547061,398071264022774,411266478346487,402469311058168,402469310533881,411265404080378,411265403556091,33650680691584670011644,31289353326164871090429,33650536567599693697278,394124871286943072905269503,33945864629959086248192,191337842970881,472847183614210,481643276636419,468448598135044,481643813507333,472846644646150,481642737668359,508035851194632,516831944216841,503637265715466,516831405248779,25962752060549764190503219527389453,2525699939344351588937154498830,25962752060549764262585005237047568,110874169618,86178107667,37635807919851809476885,379619974628471217820340503,379620269776376397173166361,257527913381994995692802331,2079954478262363281442927644956,2079965361398734984301899256093,110876397855,20203726429766389912307142815322405,295012141304800008190693670,114094936359,461828554846805744978694441,473913975381508598435877162,2476177510334555939557612818731,2297839181240535331792960917805,295012731600610359648588079,2060145022143449308805405741360,2476177510334592010144664064305,116243075378,301056917940763964056211764,291385511383846930658562358,36750364204313750999352,461828554846805749273661754,295010370147117758516138300,20852832866560408377498278493196605,278084965896596592349352255,31288614639056880046401,3268312835528038054057002471747,291386101679666085457367365,102823137607,102286266697,113023684938,2436495720376259463441191375179,297423793991242605182685516,308311653576219430940381518,28042366043830084112720,229723062631056051436032337,301057360662582140735721813,102284431702,3773395991840173693419877044567,696981374102783336584288512231770890441048,110337495385,696979375635865440794415236090395668844891,478750269027835068952154460,102285480286,3819501137640591712,295004909280271238586569059,301050571450086497807700324,308304126367774272855937381,2525627403204806843238224007526,162185370026511246986551563982979010919,113022505320,27747218134252147839338,3783299521305122794240196153707,470287788290532664729211247,67797605706495997883648211980384342388,301055294375075096216506743,1992894264339822927009259099388007521128828,696981374102704108421036125896660724355454,27009186215327559356799,3723877189608053071708579172737,461828407236833154376339844,3763492480381354750471275680135,10304702164991478401066422056653194,111948763531,301056475002715806500065678,10304702166201142054406405964435858,37192671763905632932244,111950074261,37634727005355653271960,114095002009,284125610047548079492993435,295012731672674566863458716,3723878399419406515654096589213,2357267556681259363553881133470,101211345311,308304126367774272855413152,3179184781248341435960600039842,46773449806549502104435078530350984275945695023525,2218609807291405805607284117927,2218609806404935159401411449256,2079960525695456527984223687081,2377066125382031045289468236205,302259054529800367040696752,34536232493505190302130,297430878405763610013012403,3169281252668854067275066937780,2436495720376259463441191571893,2466273982050450724810612576694,36749283289814641971641,302259202175839138057359803,308303240906033336071000508,308303093296051949375623613,37634654943360616010174,295011697718145550341771711,696981374102783336584288512231770889916865,302266581756288516842918338,37488324078818037895623,37193104116044647141836,33650104160455031427534,2357267558304590876233798455759,308312391481982579375968720,301058836456188620449812946,3773395991840173693417729036755,70456386216624323759461067773664432599,115170382296,2436495720376259463445487063513,297423351269384840449135067,461828554846790351815905757,30992789678531565930422283925426654,3783298311641415349487571767775,287752387290192786956325344,479948568225676996370371042,301058541254246842370396645,297423793991242607867564519,101210690024,479958604479581744309408234,400169500385016218778800619,70457359891139638563532955323616924142,110873776623,3733781910583005487027845075440,30506011840789780536677421982454257,25475914766627096899847914417197554,696982703574227489305465605738508566008307,308312981777792938081489396,302259497341767518455140853,24502240263406274219370601326875126,295005647204108173386584567,37635771961429442105849,2436488466673677722497690833402,1257898213499594034883698889213,195868859424670205243167230,227305210955793596409876991]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6952767711942212373015944523681122538291099326082554835796461356242543262775012600230395109341381137135471013045315341865379685213204958355191397390776260143383408904767637903723263867497052635545839818242256245842596995259512669336859918722454939439106964161640981093749664390216179940783718655213638582635638183136355162647811248666634342385196498051681315888977870597632793395889039981902141688907025723060085098281314568537184814761988422751255288433639377217157652850913774515403661442362023186847577621087421597934770912384915616688256264298987306057795014537826926575857362471092033241523051605136923466655054449379831142137349837103835408918245297789794359195951152084338341303525786899925567501114117583936393917181739604371309475517464589931681020206512243969655019742543502556079054874302124509265466140485109346287264447671552361967953877193413383917766296395314464921872969964442597961541062402574276036672369799972153640940294892441321458982044215963022059683418855536521348236269687829772566087343708359523179164734984033320031218619279124449469622524303252513297224738035056940738254700418805096787371612891048783005370251057548036536693687008533927240614780405444538043295770308155245306316778536644109327613628457929673631011610109751108940195454060666305342827168771341349278084502446894889717853019558423777362627355115804123760530434738757463859451677403360953197586581879117490185238282760420311314562475524522133367294689199757633137736810986006061459243003463437343807110993348446102812978848974371096853934883010119777270496355722753546797640658445352754219297802632562648913543636423275670390306690354119379135262357498748120399309291797683366149985935919751801822656637532532162762639876917207860487979770916154791646012810998789621565327101799754023668788866550679140084858028888092249776118821105985109626820377959928365996635861590821824265493264360066874609410515302495252383129675643005804546341209878466717519295961388044287654071333558330562820267751036372987736475142583077453840265454942209875437662068414581458161226246133605111118639011517600898122308882640512701538349137636626761927037421128597007616113687900693524753645306318734056121615748052366365142839493521735395105133294792290682259512248849050564889749123503709916097029984500712313212574429493359024876669420814041680540101004225781429876875532193795325844649018243665709285810301916539434804170092737444194509645518105523101575075791904022348697054950792063778963445863078266034821320042696518529503580368372950071718789392325790467424283738033927888783953606596102754988168683689581144155803258062877524261157507626948223239945899617670017349267954122605094789596934610956452872393643009659541535266090153352053922945113539946571471155161666633387542439832285070601181147279518299673253899414549266450730000256606973097204393250898293696734659864447516040578899437991635499201209835975888998245650588486489905447788348004564707651008412306919621184171395180225004858969990252097388229457795332769891348642518858349478445382555998600279083151873929259358977236695914662532384555807409648072356025660492817591861339414090366611331592626758138896984194459673022613087576986261312141147768884940867697348347284033073990731042870356215868404980984978213547909073393794575503751361739200944791564829432827677036379605451368680796864741734346159786653795250035016442033431783745604463951592726396815089054207466260013918763223635191408018852122505436889315267800715559851554844769649019757972280198763346372130186533645994897687648947441447063552828752717862659181476293400022307160823203574858899980270744528553866510660060849288505752148113750648765684895746976278934993326855604664692730541667530695867833221406098374913364511166798185198907772227666297021441374573673454951112143156380204581402043319412511693018181847195983507045800197065952134227008742400061987022684796957098464206052289951700364675264944295520188242852824791672655550033881640840782771354701168916840390257505244359458259233061876122598119044809747046281699848585688552422045306100266275852824347792912930494568574665514642740250594860859971125723533120770200007170257784023729377423123520994337029732175528599991038928777108714560426856573773245430197493302768058248933715659300596220327610383275370570165117734552281955503764780908323800066)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723877189608053071699988222464,276871759909884336914338306,2436495720376259463440117633539,3723878398533908688737902825989,116242878982,3763492480676610742045980365319,2436495720376259463445486866952,257528946796050270118351369,2416744296976998106867177787914,25962752021863695313052498836361739,2436488466673677724694029636109,102821302798,696982703330828645146361929322973008728594,696979375635865440794415236090395400507924,36749283285420354081305,31289353326164871647772,32027223089113253712413,3109780340941191465814249509406,25962752096817538850997489246409248,111947452961,36749337333016075899430,67798417171261757632956485501488140843,257527470516024240295744044,35130401201400319222127377108668973,2476177510334501825987165655598,305885979580639835958940207,305885979562621034839183920,114094019121,113020539442,86176993843,295005647186089369313841716,302259497341767517918794293,241814238730091270764696118,461828554846790343225610809,30506011840789780320504639868670522,2416716485041508486718147039803,1822468994867658184605565194812,37339633152170875228734,305885979562621037255627329,2466199027616526871086307971651,116241764934,295005647150034184015811143,36749283289818937463370,163514598081719703039442565708676731470,305893801864919384413311568,3819512132756869713,34831632655246777520723,1328621887211119427156409596718410164474455,111949288025,2466271563903663596975080739418,285340734711801393967174236,696981374102783355927101626065837685215838,83086648750900355681845256572353122912,301057360662648111433388644,489630011036498777707057768,3723878399124258614864468775531,32470161148251430589037,224883225155995071631200880,454574999821002989960434291,379620269776376397172642420,3783299521304906568672933286519,85080896283817780883480220993607144056,304674690433802035743036026,218839925862963825540469372,2436495720376259463439580762749,297423793991242611088888446,188614860271684261275112065,33649779844097590301315,35420667275173707649669,36601258895891119215239,20284846164662158320711406885868170,23909718829193849737868,166172485690399667443894345174160052879,696981373615926245292694270235690526577296,383168100815253521239532163320635263188547134939370132,33059484033738884518550,4540129834176254621,23909772878986988360350,32321614270791040504480,37191986873674107359906,256314707179050564649095843,83086648750900355681845256565642007205,696970071039894946381681397786508253991590,270822406301289403860783783,696982703574187872805471228394173193687720,15416493386690639906371913330037420,2436488466673677744489534001837,304672329250560597161808558,37191554706249824998064,34240472037204135482034,3773395996563116707419159270067,3763492480676610709047746138804,301058836672403184003355317,32026394321216353145527,37486702611429177889465,470287197922664710911759035,459410703171527897864082109,680637185043761743939122031412482794525376,33060384698677232177858,2466254643221347166923028042437,2515764992124333251796575064775,2515784337298990773598057009864,2515783127635229215281160000201,301058983453555100071367370,308312538371242875119604427,278084522940441686430323404,2218658173032152608243228480205,2387030109256473946003744887502,2466258271770738283597288837839,2515764992124405432535915303632,2218641246004390461198912328401,2278072040624018564600384328402,2387030107042054009225672004309,2466254643222373994235138282199,3763492480381408751883483222745,32174472690159777059547,30108185147923100734172,32173968282603196322525,32174472685761461818078,34535655966782998516447,33945143970446965805792,34535439789602838221537,34535655962384952005346,31583672463447323906787,29517529023204852634340,30107896891158669955813,36750039967126250623718,36750112020318482076391,31436639013189729227496,340930363327552033328272105,442483380261475680100225770,355439244482730615270085355,423138205676134613663027948,20203726411630140552030784188191470,308303831273901293110203119,253902021312832249476518640,295005647186089374683271921,297422908529495076428681970,308303240906033340366492403,279289906697023172663087860,19554540751508868847430991642235648,297423793973223807016080130,1257898213499540007081870234371,1257898213499503969488221246212,3783298311641415378067088446213,3109856503562975099229216084742,2476177509596668168808595821319,35049271596843900279592537636475656,493257378863210619048629001,475123491568991181428036363,484794898125908214825685773,489619974782594029768020751,489630601404366731524510481,109799379730,282920816586768161509872403,282920816586768159362388756,282920816586768155604292373,282920816586783554941096726,282920816586768157751776023,282920816586768158288646936,282920816586801147127141145,2317687329479129040465861415706,2317687329479345213251196424987,2317687329479237126858528920348,2456355958758781233551977091869,2495970040015913402349822808862,2317687329479093011668305580831,34536232493501968683808,30255578934535570723617,34682797512225863111458,4863953572553265957,25680714368654209061672,23319495072034088424235,25680678313468911031086,32470161148247404024624,20284796639806441709928708836299572,1198451700629332496592531133240,4169536812676645655879899419449,3179184781248341367782288167739,2416677798529620899475105157949,18661797760679285456988463264830270,290167876593017188353741644,10705653616837494699754504312594640719003784019,1723408403692193909041206793052,10705653612185196714507298757431316008022578019,24795342688717003559781,166173459780896683451945461498086232934,20852704107499319129676703869440871,305893801810869576514278248,291385954105665107338072937,28383405302655486450593376745870530211036480296840503657536475040368694251,170826325554774175439940065025360827376,422945898585938157021646920298802583840577331518680577674755052535,93181881048393788610386394769426486713798237524988,35569448322215824233470,20284608451157444053594772819645439]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 390833004209651643410015792660150598756292189348773184912863824484630675878708257898858124790595104319090870105357742624576891237529374578951718719792978007133655924398877356425409904724416278924056507978487502570409215725862412531838644153329071911163766326674973658502108183003980534598561184987948539088531334558421319477207659811428511680389266290111055242988318661363515256738364299850466785433918822186147889222346846953635146714999129173502860989894278121291894990507195258051264556231319709253408328620191225179112146481299292065226938707463925437259418198938369695462065803865491189234706125697409808697439821265627507561828525289403068896271725864534357977939943550041072954459488293183146021486917624886701655549039468794513223955162938376471296365015640750549382945431052910833192515199122173679815683851182893420390283188742703886871716142421668201354028242215946707880603624336150790737147761262535139945699294168705810172522620454219643167889783017343812876059868554399265826729094754453535963600429471319387352367550507614661275772518702444512853548292032419205340791122148263045130847602485663020812901680878300427276608503223045236016528885346136524989110439685289324932496719589453173308944207662991368318429579442016646773947627503034187966823499760930710567794083317224493449922304681914997512234651287920813674865986988496636582460898347776296065750922662914566317922205285170573164019139651260155018727142303970876859674444066169480758443696122033822145892389663205132416015168207986271897961092999642370625234666699792841249092990886818570243032013975873132275671967898297396272628846307165055720883020681636541977123744667953375991850364348058546411071645949860698278638746356385251384186866503651587551197123866813969022183529931657103138970531203332432786826008742595528423018677457436059010463104315344074125028101008853233385872981064157776699310514812277678605382026144994394565815071821673881241209610263265090005014272043661214680134976822991230007410574569894184655363023761439605749767238834432224845839491912866950320519764077278246685882068958968921776249298133957892205052379237484969724041402531262642352687141988508835931283628794288320348079252759567413587009234351217464742842978453742718745252290087131862799788132936686135852169575939507484542824585044081507580810364620377570679071755913521227652745926231524773569636874268416238529953935805009021485238576488143824694879820275177196891011869455042674830140797772436047905595262482308507646480934083444912318122349956567154818131318692953583896175492631920263711416039296746577437344259188611739424405435944128423800351178773694804712996154213243725236121440286761554689092131645263700053981661121639602296358552487185843850540310241931204226263422817095523071572952458764250579721550304910960905579339187298658925985690443109253240339132355529692788485446675800138991924267001449094568767749201386690675215384780417074308426556935058714733865977469433197452216575098609876504905621513216681771549202005841641539187560639225501139348747397452520431920531495007668935011269579961238273353709617454043959048576657848746405110817017631699771379307602051802754527531580356933946143801549631534414289920210152328932717062214389401726008498644343059919416880237208933317857955923981364194633798721012275254984996809061264052898067281095088356761997063214591387263424657552519885278112062713990851774241586214472836375265235674850109861748714776347080603026254417317222810015481668645190300497170457899825612517219864231257288838643190906889679000087258891729487000151149217200525692162178709787725251460070181085785033814597628886877828001159091118549850681561280137031587743238)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [308303093296032159240262714,2060145022143449308805405611192,15603942085788440124849627034671193133421187038646395197887084653428477238497468355786,30506962616218127946426125511300304,2476148492572930182314990343394,3819512132756706551,19554600181095744058267587171194104,127827493566778901502727699809703990222570053021463952867497711478604354408158771853268265,25962752096817538851023880478266666,6253324199153043715372595002687878550383849888271871907127,51227280885304987289743623409103221665410204139799003626607933,763345239154424281661693725914047674607403550005663043,2416739461273719756116578145615,28383324403065613710268977608018020543718979561772299403261326659347682685,4576066273292424575,1312287004127529658985087727291440072627585,34240472021809630516611,2317670402008627025684533745044,20447046011897116604632826269275544,308312981777792936201655705,34240327906621554660763,169491417949436385764500845661399553442,1904774467589006530104972858349220929374918127960768122338624243544575150585157118,37487134913011061200383]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18606796900729094954753951296193937867498860110856925895773204065229131247299273772298221220104761140923072493503295590048719475834592683496802653598777558111865750079582753502653598930067321501692409431943104858251256649429639726914230516857612519366373575665499880714558866403573669557562537609758838818225326388850373102442993245098628042334492041154279395318271800142973113159367706355653282142159741894528164797528627473196899250506559236966965339449708884925941979809245324050098343251725229900537941869884850081818730230533626078709848507905957123260952695756340601349587829624905045661638865984416508664444747268990677897381444222845489015938888904622755990407893191846787892210124441387695554690187709600720791441124505158941084944950173707393970148506322673371859187458906931232458755234163269613435060113234544642580080558613015257965546508383742690321873504767610204942002403562554811640735071342341994447921587989602122022162572819446337237702801829876672661190773132180543724851893747838021441519336525487199092263434609258237655126444507157448709847547472878993982183474404116088053091887970350463265032730212234302941353631061566116049536524469498625478895897717558002202085335731817868825871372983732925840046972774280024553889117029882270231092760045485908727815582794251007523649497436656340808824123624133317727864728551560077599858158594309698438000397460397028431895316150716112666193831351695917430253856001896996916942916227620964411892435082707167327399404514308489704688825466363978569108275741944830210322994471171546596021835287414959550822974990102023097193894139581788344224647674959511120864719723504004740741985718454077728017129310787313599673573109922301534183079092604228577384746265860235522685422866648310879027592571878741165035848065591711968692531575564488727899310190086547853230648220854296954604888984455020830888757713419569437975588589895208327394251616259811952845238187953269417386405166982262282697762376532092633722590893769040047038617949174989508978976618327287328747244131805126038912591950643662202485014150015894328964473867580507383660374258323723669305678340841415937322159917702920381793885466346819870506948266607627165799085760099961087357920794279969704264674266901921784854650207941686895792228866948855019816744705873068315342372563634795954438686526491121572358777845053988481205086700414319904960919421330491064036584201437096833282864667648518620238598963348814677145775095781045602348561753442694105674082366850741165498403068877869818191766365903364716738107156377922674216635087235091233350188513413758994626167801921013638062501052509030204216693861660715430018737022352471559006833246083662048964903312705402189985248045379014665234415827013795882883061923020095917382868431981417304384039757757998379784434225201525180706109190933593188540368465591108915662408859674058632864293105135061097252090436235024792821164644042326174596836363513)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30831778316589461103425851427264001,270825064199759061132023299,162185370066125326029101556459362981412,2525699944067294602927847085607,2387034944959824462117971301929,37192960029468036306485,249913038346299138246847887147439756856,167502525477800362327216208234809529932,27451007124446385706573,155537688445777277235920120474265065039,302267467019820483630143119,302267467019816075650635409,2416739461273719753907621893780,27156778182317086840470,1881891329073773311748234581658,154209028139565681923057529752102639262,156867889997223168094090569998993856205,162184639830051325739460439622682810066,155536227646769579642156153874609477335,1703601363063627824642283935449,224883226236867782588110634,188613679680063543058405168,308312391481982578569746228,3724005336778040008708385937217,2337456890013122228009368131444,2436525944407211570107343935349,264782796933714012697237367,308303831273901288814614392,34978161647371867461498,2416739461273719729718365951867,167503012097160015910174668602534074236,295012731564508993519982468,2436488466673677744489534297989,51628966326580873483670034343991611501622136425544058802149254,282914765478284221047969671,411048357058066173695498145,270826835087190140470204323,11107099725437737976165628399232131088874608552,166173297343346817027320409715485775796,3464744822817594216337503902859703469278179661488424225726414831097853,10884054161827336728421981017031644008309463039]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2571605634460541952804459451639114298454789154862977902609577331189996008295832251083442341186248374469678016091303383826964757130651324346563465870375032351306704932861690746090935827198296280620589903818848222105394818631706673840160322445496680181661581117815209934894142747403573077923792366652247426625361655616694708052959295429196957793567062338628138891542789852375820380521412739324201845782149684282599048279156471427623164895133016647179366678321490873115602650318764093553901094616252198029497229733588377177164196098839908647742292011358584286089984029741301391374483965250883314986475834212741545558957463396713914385609439763057328347477021628609473907992179040239458987472969534168683765973518493275422458760566327950979649927292775741537242412489923808227812849114190514082652658002097453646302624524833340355100247777212788293195004008984234073361729486749130043913412298609780624427031002156613413734272826910951890694647907217860507806707700164301038130421461753063561587608173365095584134678103974408317471434309646654548674204115016755309775436332586816226924359292612761330673620517366030956778295792559474865353454225063027933608929168531326190999942752890291451429212396362904553255437378017863840575636445919161985842710492437377672676742169487696221509587978323950835783715550586539583731813336852117396732608890560015318638229367782748759371187448869131861732793688432725094582241968474371201469302535458680710289342276438529981097033559351211902009223847182330372154727021975640839412793058185639831743186224993118932871047982874594834426509704368587228767728042597614561453082740741578968905888837269572152056188811147126988373560869916347480847772017370581272396856939816889597836950958343734450970201256174285309462075560933918970785448570253644103980619905917111559237750451207292429867774857035354598206005333644752129215163778430128325873409062775114797732243699014058022402407406170179757106554119975678924586297227129396097021213713639869592647542049744723438042072096594834394782104034129362604219663788118486267221926328700346679708826343454874166899348448361909923612783637275349235204786447360266739348316108317077110973726882335250237384711726958731941882495673833220320646086091775982431303459976200410805033814088194658498379217045837277691150446297285071804410430862975787180874050404242980793580757872545052278081443980093562166426305377459118411796165283742511064185039116262288617175553249725723003335095463330234991249667701429601628483121023844397340217196638631871776210405559359862767518079151420659898301009524949030657977721002664810166331955421715263163364773207065709598498891493126104163414395224635736202609038301719161698946328661242145708067908749297986724998691437610824089359311815091038157069690419361423738791475853679340667412047216079432306020633811555021590370192033364893967439965066977426693060129390077037901640309618691953392656276190260959875282035149624288144507337860545708495859919577429672542294961179840981349032524694500583803285170331712076168024573103847565379013923464189315573)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696981374102783355927101626065837685741618,5709671416650001142840272022768066078205319221,6302334118695569880105729503672540118806348705433406806070,218840368692951995351570488,297428516934256593191147578,30845766654107052021819,2218658173474874466012257720385,3921925832277013384419533461578,32173968282603196487755,34535493832798366832716,36306615475246240864334,299847992103104139846981711,3723985993964926174641591162960,3109858921414632362678089488466,9612937585880030404177053209725538007038655396531092527193,2307797108824511213115429230683,4107742508908419164,2297837972314715717163786213469,2218658173031143797527308802142,166172485690398457189837095243128576096,2238416850724183394544560216161,295012731672674566862411875,265995560126495510560413796,1312271051200812572689651131611051885205609,1350403942564537833399225782042702287706218,15172846946064592977805315045988464,1350403944430539332438731522341208832809075,36455018197933184129141,1285060426603059688524797302272658282256503,298634195532309352269355129,27451889966313866500219,34831632655242214119549,2436495720228595419067758450814,18661936393038280880805719147681919,1372184672503439754331684607323863545419910,286547741313379242513242257,34978918342278345529493,1372184672503469469728330842999769879419032,628608254103506612568437919512816461300472569293975172124856490141,25962752060549764262578405214034079,28042438110221288937633,3549179592655149219,1361289658887129437629985866436475190384811,2218658172440847987169676892332,37192905966481298561198,259947093583189105867266224,2297859734160186512993977931953,1361285005047542411262503788263600477313202,461828554846816746537982132,3109856503120091105275994413237,291386101481408735602809018,301058541308287839143499964,1361292982525234388692270779564035243088063,229723062631075845329590465,301050571432054504695732418,36602375944750834129092,34093618750726335109318,1782829525577892162237975369927,20852842772501821809555395412170952,207960034568794951560468681,2436487257009826217531498338508,4143813095423580365,301057360770741099560048848,2218658173032098565047700035793,3773395991840137655824617052370,37634727000958949562583,3423140386208717018,2466267943767591010989392140508,222466703393909317098969314,31288920883831541242084,20365421138231644363140675460995302,6302334118695569880105729503722057720377763916429371775208,34241282748907394603243,3723877189608053051911195859182,34535439789602838321391,85080895838114635599865756829499791601,270822407868612443466766578,2386991415807583766335438625012,37634781048553328580860,36749337333015270103293,25962752060549764298615998326020352,1604558906218305766707298179330,2060145022143431281212756728067,23909790886787887798533,2387032521352242679496432883975,297423351251352848142473482,1355848464654430051045276923774328571304206,165504058530138377160847418975153166608,11151712112846314364934975364545932863846324499,262368634679266714182949144,36306507388855183972634,2476167837747515523384649160987,19554233678300153756698561294375196,301058097577487400984385822,28558890586300848794977315641628959,297423794045288006176938272,2476149696628070683185024571682,34979170576848733149479,166173459780896683008791194393155672360,1742394604828461926028754881976698865064234,2466258269556318346819215956268,165508034337998357992674528516778105137,302267762492004611255802162,301057360662648111432374579,35049241881443712377145271124760884,285334093019179959473772853,25533266393684369479994,256318840042486368486103355,85080490189924980418096507144166086972,34535601934582855080254,295005647204103770776639807,2387036154918913922263687665987,74445774203715786664649797383481399621,36749301299813494135111,257528356446190115056556360,291385954159734693022898505,3723878398533872664338930374987,2505882025615091047742397356365,297422908529501671079778638,19959713518990767974763075358464336,3179184781248305345582339823954,281709381649664939238496596,2387025270895963620950886193496,2476109802076023411421133740378,270822407382285270320552283,270830672082147016885279068,228514579497248373164874078,223678285904736399758465376,228514579046818043831130465,243021246520722781740603747,253908023169185270478725872963636599141,33797822254624552360300,273244834714931881091111277,20284826335851861729320266833140078,37634654943364911503727,19148456740462739556785849406527858,37192960029470452226420,11062509097488693951017125307846814380531063161,33945143977044304173434,304682366351142062699190652,34535439789602838387069,37488324131594596030851,307104350061043847020550533,221259843537527143557634439,4594082886394812808,216422074223769754784373132,3927605124642085261,29518339688731844581776,37635645810052944599441,2525689065948707416133776316819,2387032527107626828289685723542,36750039923142027221402,228514579046659712009247131,1604558904890050121407663053212,37634745028553745963421,19960278086147424687326398017051038,459410703171512495842433439,302264220284781502705277344,295004614078322860752017825,459410555597559907776633250,308312390563164690628417955,259946208121428378947197350,279289021235282238562310567,264782796915679820830972328,1881896165367509754192568359337,2486073775323033812326495164842,1881896165367509749794790807979,162181069680248262223097648416061004204,132938216022349793812399602693749741999,165508034338067274143234313648702626224,1267792054142494204109090363827,10304553583165017636569135665093044,1312287004208619690570958978635682527713717,1263270388335738587675477683756637178698166,9087618921352024811390322480585143,1312253104594410628840993462077486409849274,19960169089388443691848181800868283,84415876746671973370733302711711668668,85080896432395979681468193672747456957,166172810535768285987940306368754325950,169496691514600756586147933799960254911,83085512698250258351621328679371315648,166173297363152648434486575964558793154,11107110617132178985172921621992952200954780099,124232813523199499542396869181042300533244967459268,3179183572322485750752964516293,691534197289090749127813928426111381805511,37045548195469024041417,276871612173769171545463245,165508683404853715440864284930820938190,11107099728096437515142092564748812680227068374,226095842306254599969642967,2505820363018980637599341615576,2436534410725430145565474986457,2971255582984216922732543416794,3179184782133857213492353767899,1743228743095197694121862142429,37191987108970669971935,461847149182795861154798049,2268180609716298261414101785058,16552139934422512410727821809162723,37340497948865331534308,34536502762275232356837,2436488466673623688094765652454,2436487257009934310518014188008,1822460533715320677875035838953,156867889997223168094144632985731602923,296213834703536110908840429,307102431437614166920010224,144236167139355567821764193569286789619,308311653576219420471171573,1399410589795486789484453142734697555499512,37340209683300512242170,1842265156787323341012868405755,299840169314225702336862717,285340734711847580704872958,217632032502421442363267583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7041257835942318351906036305365263556904022371588815374663129939813067337945420611698716448187142731828056327006101948176135042344605498335450415871190699935559071091751488771956259937452718254328706117355999326336657957930794754193740899000152375298670183825134649671484939793574962618534243152587397043980959958824199694018739343210209216490555303751659179121087311639768744326159132085561104530728680707864684441900349437760838896988480249090544633230274122518690443796748371039856284268857710751275028661074822156842341713006990770484734115939109505091603943522617611812547272165980025254996841226454358939417248727053874438739946337483338685958889858448742746721438001218516049774940541631668979498402905695597883418435543754470137584158008781314433898676694517074951990014664179571389135438876152898354247961964257530710314772771331202024846362673475602986663248676434872052577827281740716380611339503075569063342374835376288623983303970994156474829759832308086287937716811588920031132019223223066822993979806016077800569309948557737713407414554975361686456615398474554373662080945086625566507979380823838742811332953156183372948921230002588955479288434637797612693313759448331636660155893606397572381924681734451798549216526713809520074191929769916519964674828752938326461313678827841348873051105430101525086566391626524901680487399071645932425593435770049229973675293613344954160738541507135801768010530799301422902285456160209565126929231917879621764435113300257532506475976599645033336232769285221339457640259837374774072312532536562507736916827341849179787048523770815180454524841885635926895006441154161505104721207505242515727235330104171382968285057764620569851205646623773617411464838930429242972230582125146124149876885239665035747062944518362650091265033369632467069420826391603412770662407215669111531800178732197608688650690801495189621031180782485345618706498017695818701296815698550054306467855083448500166039363907266936380898960242616209938513805964811156168843003046662489407640341267305431961877534673623899411455192043059246623036220946369332560618879828384194136153385738663740073272675139221735825383170968499794414169084138137121067701110015901990940421428382727147713858412965305785302942819871720227218682605882032494274163608385641162263007597448416968626806117401817748641147491655252159324542108118126210286540749795890890395470828788843913755009461853636798260035362762602184689163935581810012287707261951376759357180566773135358377504640654080662921572506713107600308108751947306398168943586363453092118931497573856191028943333196114192685748776444124128869800746077915113942544873270275165792020875880516362557445958545165112727265296310561078128182528422838779022331145245659834171116583201555196967897184899551264415916478809322698753834360318253407437852838079233580469491288166643306644954944623314233196561049726247987970553123764469727131659336210363902979011379134105077043105043350329734773308540605896438987832848149229893912668650376187296300503552020981096306103089373881791551204865955819504314370646535731076510966039088076216306276904886970022860595319113488569289006038688810178844460280815446998897219035430259827219793068033662136096040567930464648119570866843246902467005448348974520006683456768697490231778233493596764627770099175773857986131602214510176718307386640258421961152742544011798884171115879888573834698227518763689085481585004091920215470208784105464105431207918412668195212150058223165768856695390928700255141030640333079221302350418115813068832944849332359315333635896827574740266666342440790660144147890928774398936249746964897067652428488978104883223413197147673472226965482852817454755680249859473062035775208761383978551434975027974402113361465048495537448216269944189547682848938056413962708713905997851206386115160469433698744532779455205062591988002794727669832484490802953849289)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3724005349912247896576760617472,2387025266911683102404143880705,276871169560024181851691522,305885389230764286928853508,165508034357877941549259241934612732421,295005647258153567937763846,37634727007558166059527,25962752096817538851017276697385480,33650104048291151485449,2047287610133040995634280564431437151083020,37488252021223999969809,210377887631196877067917843,270825949751560991858006549,163512407106055497606972960848680131094,2307781386147956292213910673945,291385954105731089848113692,1372180684819442497272825114518492808092189,2971186667866800910915966474784,310730685590652502401882658,297422760703314519340653096,2466199027616472814692344633897,165508845664166816708965192033545099819,279289021235262444668557869,299847992103141523242326574,2218658173031107766531266583088,3842681952546502449131768650289,2525699947904559663630645041714,227305210955813391914637875,4169535603750789950874880580148,4278471909355921905637561997878,1312253104513261183385758214297299018717751,276871169560024183193868856,162184639830051325739460424228714715705,20690444828251811459250087950948922,38872738509964866210939220399301497784383276127230622869561764325598829119,253902021709162212166834752,299838398426794626219514434,301049538324314381729176133,3723878398533872686337485445703,3109815400085126236027799542344,3783299521305122741461758974538,28883300214535330769677722660805195,2218579583702166693220635777612,3783299521305104727055732283982,2436495720228649482054496197199,284124281611710407660214865,1350402613011954167763103355039852359064149,849412585440368900802466848523251121003094,4040824896299801541337764731480,3971500254099820245943413774937,4011114335356952414740185750106,3852658010328423739553097849435,3892272091585555908349869824604,3931886162216246466022165584477,32128881893141095034789059252591198,849415244220879029128342661379044401093215,103688871290144790111308341024348052064,849415245194553544443146553105021904558689,6958513139126598181903083223097701277492255330,1017729823844460297968894850083878285528465615265929827,165508845783010271029999256279255358053,6958524029490594052434101684971610074817698407,56377825827973983312488,86239034462082791847724436537073863443970664569450,295005647258153567938288235,218841106670827722264287853,37634654943360616012398,227304768017763045266856559,1388477019642038119039463061381837851859576,217629080951382431057451641,2525685431496448285460955175547,14848506667860637198618251117599359,308312980876996044913449600,28558900526089675608296524681812610,76735117105407080251200964473166515368251611108309017691363972,297423351251339651318585998,2416686261453242200233012402833,19878583880573357099700322149079703,3179183572322215534766731336345,270822407724497255390911134,165508682988885309616833583907001473700,191033302783254999914650277,1822460534305670535827316447910,2466271563903627561578576091815,2466271563903627561579649997480,2386991416988733892787251747498,14605048427976389699159347281402544,2505811898471703312076244916914,1822468996195931855299094813363,1312271049091154754894178213048485594143413,3549170796561996470,1742349410751848924580042109241723219483320,2129479336930903436314551294650,27156904261108635736764,1355810576707077668085205784440556907010766,20690444833085301362569550825921231,2921727090159376161704480217808,19148892559434359068941996992371409,2416677798529620899475105618645,1001911597629351625514011511204796125027033,31436566948994058132188,301057360662522765765614301,165508034338052759654557145047929592543,2297839180797813474023931681504,11107110601842649133228726528562133847828732644,37635645818847963880165,3297028567968914150,2218584418816050208647251270380,2297839181240535331790813043444,1399410589551454052321699744050274311740153,1034583358044182888875039205315205367995130,849415244707825236393961784258111598369532,90986952208937075152320577257858628452220400442110,2297859734160186512993977277183,11107023490220844523708526930742678531662027521,156867727846897155285223456461086923526,36749301304219057396487,307092691448566669349493513,15416453767772203485967539201743629,20203617472900190184652652403366672,299841054757941240663939858,299836627539363550102166292,164839119984004684795064980793152117525,297422908529473087269968662,31436548934595548846872,11330134404665263943788418934530526247193025310,28383337879746933050007138822132341423710733472629650355314382176619731776,2456268906358843221427883907908,88063681319883716211778064661058449545433199811398,89893100656949148249556855375071267834986821983048,721434484685956315265143013632395765640656003256949583,763345238931160908755139966327694711092182888653658970,30992789678531565876379096182627285,745380460314478501563437346962672437931529879484767196,6302328130556559029363733172218407551150830380862642461663,6228816243121226863909629223116287410403103902066188360678,270825949499359412725259239,252571494337902819915676777259990653929,307094610071945784263023595,86239034538306042038014654771607038623857062583277,2069065681615862216261681366424210197322735,4107749086650342385,1634276720863646549063301471218,37487135018548069374964,33650104057087244508149,760343313274623674438515747765334108562040943325879292,2436488466673281339729984232446,301050128710209930880228351]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 986348672574216186800084743399180963896086835383142813491044968185731011202845452658875434442943173771921449235396764457409140322779185588677066620091014288402647868794078368113046185062419185593553119385852402161485330780571452577978619753708255080153676908346758955297952736857596732928618335188399230569137539444580174533313794435955391398061637026423626267111880752126868175179805455151212961203405005868865901339671987975687348827285782920336623111131036941731290997677150833620770987012874442919020167245963031975205577656022576748464875000156192946062097284582376382070064620346095227808372620521029017217858095429652938012123698417493399479528983093910292136451736887759849715393806112276771834451485789972897688950882441754026034181819427043906537373292926115289508502597833954239331287008440644819195462696622759264560606701513829229704213985033546501390948283260600639153490552716749352664623892814357810826395711375423035233017041083743719404884995420802046273198939495295536993785622965631837918846462978009069695427327090797768937558806659512695218769734614002494046088629834713083865792101801899041671138143320800761947896184872382422344867852353157388744869268217281882711017643882079072430343014953928344225887186560435690105356393264145581921654005234199076166980276762697952637135328718678912961535108536942096074456469588196651577780356637211853398245423403481909370569494954252456510738634494565758454157950366705234941252212247328158841923887239874131671214940964660340225767553476964845883364858885468926581560757430559244633689385663576707447867041502465263017591304870043056913617182459656774179687350836402807205346381785139666389283404126251922193097540507049447955544692716594922313037650684310892239702521141047976323462275171529568818798767605476451981521816001894700507671642025837087859863890823324310220566516434412836505200840482180938422781869572097428791433808797513386700177130845678775546536846990172133964945439816215293445637693183873635566964484847245226044605046441032863742649333902689340160579826099181823956683406443504779265971691947422268959516010391911464397708905660969555034741013133371216330194679539582986196841460639762184306397390511882109684929082683607668783677545319270751258248818544023115135894634990559597999937529335272371906652773203420118129318530765543618595917641226109893586762575776806350060087471342367405083955831084662235907346173663503831115230373555002036748513577242770329223273700473794918169335597337318834060301768611370827358791006125430830147353317947322138479593357073460871073956110478421512334068251455382820175287201212732694980705020727213410861986066644377401759098568838905869184628217908101502813791071831306083181935169499260061988589377683794312569576812319546890067081440095367895694206214699674071284626694698020982490302364991907574928409382701497293510741329361896918859292901836918239018448742505283626293253650117639559822478954365919572918282418605902466976654780547173698980626284185799054002706365213670095036771580175784557005694782122262604483532293876827833664534561810215160065458701976974197266099200409215687962276159805137543457056277264211250520413356897035331533553016758672481984376182166115835416240880028691905650617855403154900111068074124389974349169591800748136756128383949235455198723741917734808343551148313978984349486612159358533946362943275734940606871955901300639809918963052158913787718183114723124544743399765185854551424841258457021462371590)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [84777398911387017585640409411558097928207142362118,2047307549526969234807441359943370072661019,160191122354913103394209757267808361500,30831718941419152816609086880488478,3783299521305122723869572930593,103688871290148416888767184911872171042,22716853391916786698027702912457771,696981373615767788967370575634326090685564,696982703574217560394166525173456816282753,257528799204034895367740582,3825483055347323281070230066113280890452743019013804858538,257528356446190115055901869,1713513347186993917326355471534,11330079953501054794787880914543494059533409461,302259054529800367040470202,17039081617351970857725680492471241819757157563,297423793973223808626891964,297422760919513692418055360,1350403942564537838235371818403174439132357,31338430794094410944875973737767286659651998662396132132265158,466979008825040026677786605558324281185314102087392466,769327164374579959639127584499317328021330600888507641,2387036154918914045417848610044,132937647976213471802631396047627099389,2109697680940103650995024862462,18986029086860712861601491963485439,6302292210865442960214705509469040481013055251259323194625,31731696813386354171138,37339525052583531093251,27747164064665387048196,26714002272551601184005,36750166096499361029382,34831578539479455079687,188615009359097020036291848,301049538270257989645081865,461828407164722774384024842,221258367852090647583956235,259946060457416992473521420,295004613916182279050861837,20203617472906831012519182473239822,1257880076069948437562737532175,160191284693422927431077164956466945296,154207811066227980487726107126255197457,164839119984004683317632083842968067346,1881891329073755308344841182483,10385802025136883935279261779664148,10304672454427731124352693495110933,1355841817540865734380164195224895850683670,1355841817540865734381934938523191705738519,20203696703488673520364641367891224,1355837828396099185023013541350424353578265,1372160081785507831076795105509058462752026,2466261898843615266239899639069,14686207776951201360234200389524767,165506167970094456809701021045717081377,1350402613011954152046180508919886081432866,81853548186593037870064481060550849173017295068451,166173459780906357072363864557716839716,295005499630151183516179749,2684042602616583148923848367398,1372184677047283867656652486919145144261927,10749993766391024086415186473684822071884782889,2545513032424336043826134097209,11463971548945603791223351654129248857957997884,3464761276858046486079638532815742844635638319752769258088708650704194,307093723817714255209831748,20852783340498275064686309718924614,5149968548853448087524768800466336656951495453456585930833270789053771,1355806588455182839598899152927387949079957,3464771149885390413315891462658062772258855524277269110656176640368022,769331915013371649054751447374643672539191236937784738,1274152777856080233963120185355731351772584,88063681319885046007711031458710537396011471347114,310731423892980938812857771,3464771149885390413313333433352095532889966180288915551631786306837988,306633840647566873481064680652974617306260248633598605397560458046952369833450037849654888515498684372295572571495935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4764735910688562779675955790651421458603950752502876983817212677060708194397244813991712465520532762870787721753689316220860377341742070551685901402568474044655552104705970548636659166733183725293302388457397563090458619153667394054846187552972838814912479304027298598017024011922562927518685045753897902342073189872081877037798037298679193588309200593867406594347842570675348633931319927098191522920627701389728780358289845324328084974569139550522047002494839635313746515249575493400720757308895072664504635961318076270566945159400317037207337481503740093700346785720385660198494192350773177305414495207078973757611437407300977543361033958689553328082183253076902197574845666675512704175767540516332719539680998802046690834098951143088308738580228416943725598326658257960446399029080987925532670017165375304286021347262843729575107990734325392548860303166853308124684051252380306562721918974945988656301685476842097637223420396104026112545062450579172607101935343578438575286941379873278914351592636740244892727519790087152091129679583769493392965564842456349941017591253865767232104606179463149494970825241707064721253649500880167365217946533747263448482948495253834794524932469758488535465178449737225985622719924850929548316843766700693768438179395033601618475492385634809457286441206767840625278317161213347146759692966768571505859986136370176355026808640260023418192266341666052268682209686451038715098515394956610811295047187383669649897549252077633392341055226547439477025699151079049176303482857418537083229497869445184465363014497488217953736091627945164967104466007554331891315434812065137026993077713688023129936385001332698697811052145158166829630983432139705544102937147208904372871218111588382944693829615180935350645683916278166489473831230469678024413486148054652319615239599129437363909096248101289070721714752949943305115325901894352552705755182531234797053288398102001745406301812699117386170883154040752044808043847343696288577141321785581098056898617751634579784590413440842926931930671320820568060257366215807405671692154089793379024637267723681614461209437756832156742105527460671387298325324607733102953794189397904915920503484578856182891084816127746941811725691999910534271682838501692158467886430335915792801880875967123688595946631322631265632309487791980129638988624028338821195664974107193970677541694842183225912253041889299738483548926500157354485865803765520355422326397209463307038650869729119880058022447499724192003591726798551643309894487814247396895192237204597249537871942394654350687114625469690569317759988647057550687891244459405001550176842065747602558999246285524342984400206164280060977647238130607188757015762655419708788426664507610112581731164292528712454664165714633985204749840295113636866730420879548112009326175658804997295061507639843053508005684462422265903246391392949717780111556375315417498735019408894728560552287432142347638474328754691046133897286756567866812515997169384596128354955289047132850277806090631019242057191021548662979885573958539162092981254565061774115890800333337003786766896678806475084679438302041079362343639644093797754881072671851679424253324332262215662988096430063083603718)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4468072241212071473,301058835699517911549025889,2476177510334555939558418128506,16876708004474027545061297603485307,1399410589551463972768451295272976413236861,264781763735840319162916480,2466202654394021743740245516123,155536227834967902260212982032114786142,276871759891869938404859821,93911471977828523793493732131549073558883594543022,3109852884902137712962876284847,168167463429681738999571248670953447347,103682542376068996721734493098010091444,11107034378591972065180005241010737131916500919,1285060426521840917223159052494453521686467,10973001218376330357439787734201171495537745862,706470171562447216413640861775101876545089741851074506,286547594045645034651262923,10214906550055186771388298875698439845550366671,20852783346543937684947298684772304,769333011496427907285842461396684167579129392489439185,769331915013371655700972575756767530502155191268024279,769331915147197910280551237807306987728149234590818264,1941308821377711254501098430425,307104351340303661748002778,1355809912093139185866904084570777188179935,20447016290455841378974566117941217,295005647204103772118818786,295005056854223827994550244,259947093583189105867464677,251482546468226288100483047,3464748115433646903008578488236574199382201470310129954747273964298239]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3419895878778593822588390729447327394605614743437942215580883930858039377844543577124475741690915787636857970615117744197467577544586057177819902430290256218826086340492031866134478184426121167955488203825977403686604867333688395076813951358784824438020911192562305260357113706757654576410421870976375903261333494364385403560980444394702220327222463693789785168725566033410863826115620461376374949999093232294146767225692073779537601868160834064057920762352759836460700744447194762084537217916639692990034828760721684029841360014519087265439053885187368583156451829941943316373114767220064469939205700181702484697537475981249977883949053660810179074991450373449736576163027470375844740076277244807137296410186184408918745893453110026550314480096920225602988579993499180278899781495767141954936340489480275925921769866297465031206367821344858027716482612672821594680812123737397522014980429957380552468647737205807635594660660899079823615483476677155608966303611426325561412591543121640816861178427025543660516204476172231598589329706161388001865537187676124319360055700353333150108860449845605819848906596830847903986668628167223265249457014543832990989837006396104022086417140933481986701988169136194702166796398168332930176316479117661577081935727710834157323013431092045699440383853880729026981775299593280267950393938565600659672662080547823408347658637659826627186921385699310430752859562885040971292610044550547445848513136647137232556262675174776199085161181998739575165002122451663984475627274880648804774187275284008016819987577125660212250227114049964010000519912146498515753255323630982993727738450217858431360544708311322831438127801625052593149712362263056629345534679496468460525590710286004782255929833801451828841621854466858894198956677512558098943076760684399856549345529703037866720375346591163095415374960116230099714182207838747732420035197582658680553480243544673818337424135026907250453252361159160283494890733638303862367441269331443854238072314362187500032565068834610402403360823542634152849761146129835222938340101194668672050715177022175632743370477448664092045718259386867047599135323413793369979565911494013205740254527193337794251124101472906665623193704133543815304607190823826239476931279189042958112778920452805646871632127323854008112875106839389360256450263714152222383379849845056875206289147169564352939512632281112945126767612127962881825112318676071308131350711271393034078142156337992731214586760297515618972727789187531586988126327085243312204604184545136486126318626789320676027762502469511411347136693081610830946511824754521030855085259494250677594047125715972448991923812482047926497644986919796007689958836969601133670579455463660945968305764700801484227217479799344918902329991716371518645873293301023235046817708370106404966179662122846955190202562190909451077859247810506896593018250707205680783433773115607673907368314987651671069118711658644678241243400706796870781176906988)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6228762358285271203919088866868427142680961668498397732865,166173459780896683451999504693614682114,299839283870510164278190101,28383378299914451188815750432567789057213500496812491141020715804712116276,232516635302551308161371880129051715341809385994002105046362185640248081260695,232516635032899184138778627543595550996814082685971491335763388217727021621415,222469359995307095705198761,23192981607018043212671059646808382825557152250557643741967381816921477198237712392478,51024696959358546859622373110778712164278654791658308822245675,2297839181240535336194228265355,51628696565447985422693210633818326379932423217511519667233254,30911660040108546434440618560201191,11240904170040872927755462138354692151061553641,760343313363881092436545800578670798606574533475181038,232516635208191494826344640847717162488240017799656935434365924706493796327934,760343313363881109052139166518341824437606009923314175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 19065313662882916215079194550004748489700027194979310691775700437613673967026756656533633509780906676904499718330114013817497076172135395981428775303178424134881731069475526356821478043797088958229132269196512765656169692039365591805219444661824040454031885495402035253319013894126221930439555668411040646813007853934665097410972669794990089897199744398867722314249863558914538243996224848217726077921588774266469102419059633942636184111231639150888741322793904088260146628160725377236140614618931736927327222093772438550916235605931684305767575584623203309085873921989504304511047379640744151491480852155063281802140342558173958498965651316735414780479701935343218890141414721052386951648240267392789622552884123810560614869786693818825194527068179977907416216417977551815104365236977439418773050925338268170571810706538730818371927575833140057493231355593139253598822449555783649337106904013043524219545077048769351295502414269235753828962441291548171014463506383765338288939312984464592005377308247617359525414250233100749756859150293704839625454613082877556965318228617129949928996037375291796358917842856910688052668590093118377186400188062669327119589789230515435808053744732426670430721331089313534251777953126035915847108996575565252954972484731781469936158335719399856431765518418611775623519571151465927827499814216761928722536185304180241257955282304591688630944147961039247470671008127559135670512464814619330465125522523511865368296382168173280432361017292281436926380315174698661577208309144819982420614436268364181566878711172051885954584496397770606818624325213996990826618969901038583773993261063864732572572014033788191367342969494661268539998837592992184371080520304172135391994443017756952136129453683443921068445202181131331426136280715026678570455759353318869039954523933818783878607407774229196981089257038694433956237038850336886236587762237138842946329044850170229608827811858714752064203299658975991285198217480395829181738192132526401549757947942499985840856926023782796018086909579442039551578663792355094272172141586594511717140918244612935503069288164519530273563060328636470829997147663009563910947555636553844393887204552885211049301931269528148963410509223433817373622448426770673345944955343577299723911723204268351100052889395061282495764917569347408157003598703885102977140357050599627009562001795930348532559418008605116884005720195934634257833932244734712191935681980369690112763997606938602545816619756120848964476224380289392351760622016052737569210186125185659529759540288519452383891512353251596119049187735395250979115657256879669599239451867432433799277954227210394658325191025100837105668688462930159811447409051753788519776390924091885515790596607274671755192496059243204311518868865927220731731319712996901863327735531686380821215707686786342689820697306682293624967943289056959511684150347265583732721559161008052542)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2416686261896018120989047169554,28383378342703997578481675806534935626145954053251941490091219862915261074,6302331123711912283043604813698526169425308591248529826537,92815345869614391166580439444587842927812330529515,20203617472901961162155721067733740,264781025523790604961161966,229721881895267356502237935,252573927672395255930773308916311663344,14273789204754343097091482047198771219476128520,273244834823031467629716235,299847252377682207286141727,3464767858876275773898058989040530777071567542369724706536571660018479,167498306201748623884525999875978076976,1312271049172284393308785020851666335703859,1383056429903488014024585025235762703639348,6302292200999905342353090678924551038881771392189508494134,16227740231471371069657152834380599,3464762925577558910365654439864478503405118495517538965547335591797564,3464771154908150816187229274695098644041451337034345501452294274556741,257528946796050267701945159,3464771154908248916855760468701216138859368775526440892961027198427998,14273859954239670679577932584603302175055848288,1372184007889431958353581446328524059353979,3464762925577362735958954425233864082524051389542548153118109446579082,35340365613633534748513062512374311322290102416728654110467728182583632784,24339961226687048228242968230929297,417995523136049929779782570146383003711321641097564674575720784800,28383337866582896591434496232877806712063455469479909902618720379452924868,70273907746766854625748218095729343448821908095769941217972110579190665358321846444654445015348323327]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17223527335520535620797332677455859005474456472871141203119578625137273419379090319600241112325991428120074662184752810307386577602894832605911311256402229262119022585781582945451416961765433178760439907744003040293360921580236591519729214408280226160165084967095770630282750076310470361646504250802277375012392433943255288364311259227043345910408039880725136162808762403910628949259156446988177763601483583557207184063914511467258304176806539140263279092904961950166799999685785394817413185944901020693438310076377809116969220324118529000408953023257749876462086330567505405913864994513197986394916768982331601633291535671385442730615196852871089667596848604891527079207983250325834877904596332670685234414749483905434211592057223608110878287734644933942796376568655587030040457338637023529995131781557771620215714190500237272600964166235462483538028336250939467588060963240271786725470018609341911457055305633433661687482388499612598344218350360582390127373382082296656663743859971483934813309510315217741830858024547052109998754705416156211539909521375502019685582845922206771850008702430872779428594369284222418800148909647653752002336752356470210514347741594933558541066201515705286038158382570650618365812013907443670249000917548111112735798141276225572309776870309452420452079015497414838137229708704183682126301223720910178016056547229176801502534525443271294687869515495024903397981188870547327650798356532992172104046923786537381710104217376755702237064688373288886603903251976275252735725178197245972161433130142643504850820906123909811578752294526874068436691474859158285041794517302484413952600772198978540555410402696882533786085311128633872223237245696866679175409474325865443732369228942344730714955706822574710072721421603242804785100656784589325925612154687174966751183422553840046973039146998801598897394873872960508281499815547373989416211002115961665745489925922898615911211202731608912331374409713920928579318486450758448282875728011573287110406122315179933019776612691000121438431778297925418159423948360845258629403160054289179646940974951154939896991457854660342865224643833042262809388725489795222172124680223828376217385877980239986097128642601445984229419987009958483211747253229726241335321574926820443978160525127375995363600097455668817761526767843385850395051865598781189746405735552965416509595899902982542715696367840706796269295373326011294555110006205456028883096408896533868606152474051770365657787898594072895769658441826179767708876034931752277691234755840803034564684512701995156692795890852747246362731310789176236115448312750249565618999208135378908239958002445707372864016881524742526642974359940703647068919083646163363216634302953111989926120757622069856900260091635074218485269113669242038940040941753899578388819066533111943860743195336927584603138555222263135583929264904658354552725385628736047617777210760036516371306831480524846592583465284443047600)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [301050276302181319259104385,257528356446190116398081155,2545513033014703918377827083396,256321348637542010306765959,301049538378357579942175880,10883765568480735634637458069083190346751288458,2416739461273719729719708132586,167502525002367305317672434099403531501,305894243776030252389770479,2297839181092961383599183144178,18824027328157957710540156440847603,20527650699663621501297363111519476,19797929612346304102956218670294263,92815345869614391166570532296610657326187554940157,37634672962157171811714,2387028896198043255503705384326,222469359995293901565764999,93911471977828522657649030566440497760653389211018,28383418785915007419083779891367504520706665518934047032217101245027853707,270830672514492581113636237,20690494353107233696643382552438161,1904750941136173959796106094053301066545137925688665147023001824216234315716896147,1388477019642008408478520212255240272881047,37339579102378276300185,19797929608717460338546900405560733,2387025266911773189790659454366,304675872952972190299071903,2386991415808124235677608486305,618741051983561578488737469633438086093327823807750568452659815843,11374741344233143026665970424520516869722547622,1132576038193868484915195230697409452713385,301049243176385011509765547,6302385010010440304741216033553454000556257340604761449903,20852803126980523401078909984089522,1350403942564537838235371818387785034737075,297423793973223811311674805,280497946928776286155482550,297423793991242609478182327,2525699947904433569438148830648,31583672463447324009913,1361292982525184873510027553890273642751421,2525618940281203519462140945854,191033303774046917936162239,31731822944967077963201,379619974628471217819821506,419654286280940115933173631731898747582434223721605469794108057036,169491742517500391765453805984781575633,1328622551013761495000039131085797730428371,85080734143383199721626390246577939925,2047347418577496177410013833326671870895575,276871612317917347922945497,93180944319081497577193162965064034000195044648417,19229834001948184766542715505780196,5910009275019545212904908208135164281496153013660848891366,2387034944959824495105736058345,1399410588902951807640908796731799095879146,422945898291684050687276311218254659972402045923915337964347860464,763344508180630834655385001966659083182186337988912632,6253270316144589419448122156964197410889544647517301253628,742392419592605389703861902285959413573117903785600511]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1707169609477046059401552267800663557683066926639472105595396375962901504861007519406578168792487928226337053941706403826519194014720304107120338243737213808011975111288652259228969530002812505434674084620264899775179887241516208647210643026929193401006455407358785230041321245097424148766643824008952958606876627395788464520354624499595563334895689755832027524846906203089930900704091756795046183567321453521498699507715823718236861777030252168612987346500929871094960585313947221855225638426262383283021158582986531763098918027895558209864801089692376169896925073765519486152421973499282549328184558892951291372567329536719415850534401626988128706836858117661803450770940278271224132159776287382005359106841202557098401390639036786851076844477206366709374837597631159416160572304449027772931948919185069845341547024857586658278943492800955011930208089223529524752782458916472049536675146950414834482019471529608501721451487097348510424649152468819879373941205852032006363463477434180049149684024317634745971647927927060259213845737670317027715311101637562404361906634822408328406226085541939208953662850805854129945330778622328940000440412642026045598032700992507369267091794308878666695142703531975901249012661986260165327372994153037300787610056018666735668570188469035630765876537103291947881653266036275379951828247448522781907694722960633591512709837467724636664134158966065125526940379133260999099819690936854786844247491768804030923549702976264793293020449010959322805184476397693471651461494130065900458546101014378166520696049795184447598847048850464946336406512767903535785062737315618988505759137302357640589703676892480784263253020006527692586536085608766062402271897305072096657854586108922277669859736104015707357896257743789485878910950245175847427008529465093939009497125683990044452022725353731174589061479217175107058421632223424366437087524397230490991251308837378942117746170754415657634966368687200029746279634859720017044770125956234978514869101237810881049804645014851587113150288636604466196638766390298500953812089917192323402686087487053381896029688457489602110178305113399317757228463718270431999884579108378491549557295624528400821169270895023097623431794438166276682510721737565714346671280389852266472853875900236880768977542020050155484642137886474755236690806622746673085823495960453884133218641219206968227519633228914036761701841443761774611013545253830215615782196495990396256907450340672716676635571595680810513135632472878019364470393435151215481649964903529634164613422727461255774073601563575796000543066448032151214187626166003839545811710744019149245098106734731156594457230145295344429764103171989243107537995891060841185109106556683194102983371985943517549488995600521010443356605863717406423621616467514605682251520597949315059079816889524488028067881477580264123398921586916648161257942933439537845846370534313644430986824211684383885736508149990534836440830112542044877993297444767219632750070508328633902394313312511721293213413689119313303976406759078953273319591403587821165943342031267189240629644)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51629137975060916522983240666920293273885660793423344981387048,422945898291699028157304569047793208090756840022921436273354614724,117296568785136346922474370951302518535864145815505,227992844141242737385381224197896545423600498538568546076868299308460321646550,15603949495577304665660233277075548815096092776948898707379825796539641923779567691775]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9135957652195754501005337252731317085910963786786093508508747469043882863194701237219338102542880289043379533859596197726331049815659098146289895236603133480396693820871849621081391470817734628797526840018397497645895423020338564543959907567393617898674897289939253876932875925701600762646032896808685511278801040764532775960363656520541327164029141936601466260231959138822985374189264219978166592792311221175141086862389730300755630494629912623131842776712698382194774527756641822420529999973470962565637556570263736033015143939384919022713113027446936457552969621720439666252309016194709015465653706669933185753509128880526160560735934924014989097168282029323320843572324382174808712362469462016340188493749200798657692982989905111494866218975354451255457457235069922799334354652104767379931971234249990279400181142186724873869981454876410875077767129723404266714751312711747777061015388798618520282228069871066154330895058911686853420799098687676711383422684244437529656526395167602965408972638553593748664748175968673961634373572835912160240985974435513617433059691687905673570131519685497529763234976176522840194175765855799975041457508428735282784263332938319619407983172675849503800049422923792267906292308429566899820921500227479157036376469174005252897550248180672572859710342344896929027550595330125554168683961081689651938703558938266860930247712184645204147699290018011197633128862557593693330605316528995801680253595134272880763500102339286714476871724996611040374788479476153478312824349810796759664088537200819290007152685217988878595652964894099890273073639315615565364658820162490108973154186780917693347435369494195052244803438910577424883669347589709728866303158949453151956735722273011216286894212443429819573103791206860897782968632219478436399061246032920329923135435022047276103589760095713009155803547528115870822830278351371032323941191492921424136165788975373292836688103185720833472698407369984565969688475292489618102290252058292302212186580231015133782327360853873448547999153670514613240806960541185107568592208932452358282849645027196159279019704054438036963772402508734800682338032923834216028618835650342246008248092503610224381500546479316582501292496235157222034858306036436063557283318625844390651299945608157019161844963692211800414719103148223454907781750302308575484032512246232440415717891903162712481643594721436572709163225607449322053998113055073535964714150189443677027781274564118629631702458380070424713682119464258845144224564601829318851709631892101644299269282596415046391212199739394255162416176218151767952711893718832237533145363044025529549597579273652769222282245617961299010491093004144792993405848253732274888743907640579507259680320426583236225883648508223507222840073289598334066096720875542704822153120656)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [32026880723170248697924,31140950614475461437509,10973240797101630572086985925557503430237104200,769334107756503947422177657397041682120933947449682064,34535710009978527066325,299844891680778949317241093,6302385006721303286496977620473664979263311239168429795607,28383418767816065011286367964687516316760172341777922341557660061424036183,93912854890818191020177942511573282487109877115228,1904778991159338943508138131216421213353042015282157184726325815869642858017204625,422945898291684058725758345770272639440978793527188841984177351084,422945898291684050687276311214932239020025312430356323300543441377,422945898291684055072004252443015343931766711736481292844345993723,50624679118714077630617149165767376263514607558343112811751935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 291825272673297623215650165529711332346973528772787729734416645304649686156093584816890523740792611355842291595703894718404527591918868619682517017358556182968730311446096248769605798642983748774487674561639176469405700220674622777666026185381714113137826118511698086096307996809633005749103350629025443982266868713265693412301781866008618422857281323795046674151137817656108090802743795503822594755213334274944326565863699988385874451437617928744463426398747511423157470086740448844536833313591306168297106247945856647442289304480171441514402701496953476970397389821198361765831714573159976438728322614059992752721112350888941270235649423653344770250566268663413448160086896998606052486442860022227785927610214361780069331813161520405289820121213024813870996901835501040016335696197967556321130800571720446008871488519603306925547663429454593185476727783611340960047127722602710480515765484599882721686722282100687607558623365734494920616852461768170008434804890871978727285725561041678525337721857488166619108124625909652887069524179512037805861247486550138440527235782519798071073361917152340579188640769513238449840205684413121098166955816210220120855347702494093512133806960683621905027561535073789919309612824435515893986981473351742405252389880568616045366614749859906125019575461941608666755206170216675442056002521128080172686657400584431060829449252361021468582552372919358219473905505598510058385914233205730293782911811208678707509188203103389884095838653801865901666221133050411660442280141210339383274969134170761895267763291430485903531405754380929882129241535708283909245141153803912569133991377792825656989797038558164617899461894391995319382459561232363497007945228978701032426658617610691862850506193344881734592740412008897094563657048439473899376572151406642113431051729198812042898444723860239752481751147955160603347914922531785156048173938791204146998755941738569570013814732400866425203292483349131688775984931283516160495916916305504627584090753186208855685831253844477349173985676175539109961792716509128471779106429940789879367587113445756488497393629291573238215025459431843879507916096722691573911712201145463380340625813247350270069263473434400468589854286475243934469114740581548004389081316487564202795510426365353355174887309808751759751844549573113699703802534999891474183393147029904189322914869460871547875086819915889617925077790140261402470841861310995103148449987259259023240016819954812555792146486781529822112616359501268467851041405729548638813270397623000485265371916895204496034797809243332741402628895180605258554661627624553679257458111367204095989244196092485981530476015600986850720052808073799707360300842987763668815860577923783264316849087357252514765679931778580702406976539987237186393541413079890051834122559140278510669898222031983041742714669316804523151394820605537)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6302385006721080104817097056134512218209535112087780338237,2069065681615862216261681366424210197326422,680631867726080869210926761216704152119895,6302385006721704699910551171690212622192218909675537443485,6302385006721080273600474443507234206666591036645078608542,9318039867473340079527091563283335589439313604057886501539,279289906697023172663290533,3723878399419406447471489755814,301050276248127125394172583,10304662507381364878620179015969450,257527913670269359289576124,92816461081100220736602829895634927973297193429694,28383000808003156778158337913861641887720883360169608108795201679457659595,10304702164988673973479291074095820,85080734143383199721572292067951684301,93912810332915841398596389485480979141724111514319,20527650698454400425713153759652560,2525623776427347999349089086163,85080734083956028926662957472991423188,37634745028553745443541,122303256102468868907311967960690469590,46773449806549502104435078530350984275945426692823,57004273538212893799881508569539671062247340124888,11330118039870736900258375333520554983353330395,126291913823769722112944677404126489313,212686865177167964631703080961911335650,93911471977828522657649030566440407671068655758051,19797493856243254465378243482364644,228514579497248373164878565,218840516320954349440084710,218839925862963826614217447,304677644146900954252749544,304677644146914148392282857,30107896884559181425386,34535439787401395219179,218839925989115193715469036,204332816153739643618994925,291386101679529702525381358,291377246161510411371686639,291377246269596802428578544,284125167019377330106542833,305886127100489819698899698,228513103577578491305929459,228512217863613990256388852,228512218025776562190559989,226094366350518506822183670,2505811895961072603014573730551,188613828623330326076074744,204332816027588276517743353,2466202654098675638393698659067,166172485690399667443894345171471870716,19148446842987497111691134459849469,34535601934582582520580,116985045916353089963943431456661842693,2505813108578240876911889623814,165508682969075851136628270221006613255,154205377038411748858817700849389546248,19797483953931865911878680916667145,20447016290454365351191904383314698,167502525002367304874716382547309669132,10973240797101630572086985925539460442811181838,15173064850109793715684366141500175,3169277630613869799247730158353,36602159508052907961107,275668146175924032565717781,11463802731668926757755840691326998962422819619,696969406425897053925368457537443566365477,19797454239743702809986264134232871,3109777922941762106782305299240,103688871230718832227111657741396880171,12657233855728945638843095019825964,473921944663196409300658989,479966573761269555174189870,493264757849096867300649775,484802277111794463077706544,489637980390252979776531249,470295167276418912981232434,475130870554877429680057139,3921982652971325077480039918388,1173454295151523350100478523366777042496066814380747574,12657273474646496345280767196277559,12657273489155673152846862868163384,103690088234701664036984491982849977146,57004139652063299433443398268718696713600031927100,103688871290144790111236274634217106237,9219960152857923187147639239332647414405950425437859359551,57004273538212893799881506151097591940427826473794,34535439787402737396547,210377886208024209373014896,6302385000508270871242805721803413330138214507986568489842,28383230028441733036622037640488551676032351723739245658182774804882271166,11240817014549757026186907288828710173692406778,232513542619161860326673107184240852849748281944288380394765544038734265986043,51628966284663177997668928338146521214227656945214738318371839]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 634243428975752847774045936913164571445543627044277324402977857726972120975177555340613468106373479883211511070122139622292699789805325303956585597778085422240961712408787173521705850639265813515529543496636454231688229631590020113409268987341897708478085612262756574707651884888577323486258473151312423607868334710373362635030960851944657002007010026163501827234727515514412800602374833152384386525751273012172949653479046766226678582845615484600962568336382174242667985693763733439859689949759717981667790514134666416550168406692916731009239812739123311963575605319074716397354758366279150931897911054784948294141192775986139869109056291222668438626776657332621204515138900711753293564367467717123329099821201422672349859126738050609920431656545392565278784274236440757810522945036660405677426762295075710136867145096067519389117225109392146784062215578144065909805285778274462534836061312570408148892803270168908814534730851111064488977984005589588057370929960623041579660618906109091332711800414778542853039339220483752062076837347376871793051237693669213112394346392766071845539167177680026395492779819954919101779395111481525778425609644514280759186098670794829242186290198330013952504079707068473428771530195051495055768858040377379329293160298376413613243620322799561512289281027562851032608136885150339710899194214119648817254956503088344461994722497273744147488722783982896972406460762864068754282413980299699746709238594402549724382215875742101391190506558449632738809889943481892350250949593657917352522455299191724178316656016612679292286389598179131491718324782832802475815178715680883586879805804375266978396858175244094895271316036056035304025353498013106842884754776231644204244700891947955508986483679285219649908039107915507682607386035448595493696663807182088794086450065022260344178009423902010635748590342508576939476472851279404218553920691546600045806764630590348989027991449224184636565483286067310707045017944394484352565498406980105228463645134153097145702423413381754076287219468841041515836002206001921658668091514175946827134455100821397838080156501718924483002717967286823317504694880933916961355558398829031227654971269063159716939532730998336227803899131591783913244777395044384656880220627472261663768287426691823248781561912687020672409177660299904261009349549453161784392322951598356949431932209390238403966872618168635569951527989338388023664646121301984725093759902285969947914848526382016369719415334945846941580148865815597842245418677982312857710335088322338972134398279618838632760030974426654120271810390620997313609537288914883183590109571519240693984438410173577942194115706037899200897779376036114491468484136658473928066379653572241938482045471519616232801325406041009649550450792422006336560672319580836126208827761279231574724894250769787055378029039314210342127271928578155607994565322275330736795657238300498086714148799779357177718725680478583084534575208750605756869626292451055587009999427790632435108511688027473696432781431303941175324518624429518764018234143474790199287789497131788845648672126837833085713428514388892915865391504710796133804496907337979430531017486255787312463889577461928153196092344456274477775369860998844846375697090501881247938180188616286025486066925828)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3179184782133839126515875097650,30830530399284500837718460707810355,769322778442393051635708454416772993207748267292372211,12657273481902561029092044146879732,3109834742898240070094595468534,10385792149422749001145461331373307,748378731548155945006366071413098207939578939913448704,162184639830034396645680959728705973506,342149030325201829257686275,103688871270337749187594351446072372485,2515764992124387294992103517446,4576211425201859849,270822703088575216857525514,154205377107742435687897043001334967564,160190148521906402795225599551141195024,3783299521305050683868794793233,1941308821377711265497288453394,36749175161640532421908,85080734083975371739830841334800854293,278084522940441689919991062,37487819466751489387802,37339579102378276826395,33797732176031713471772,20203142045897993512770161129434397,302267762221753456221334814,308303683645916501410688287,11285527432525456936766253491394757554244300066,1257893372483076767402978749731,3464721778320697848896281483625688706672510999402448900869753307802917,6958524038797704833726093827901603910305852710,85079273245348761317871070309357366567,1339506933239945138193621799231560516807976,291380788206617160766237995,9367750259541386158687954702338563943871333206248930553146,85080409377202842645930999019253574971,10142403234178928956058094315941180,13381971624003563297959823989270695592199368001,57004228855036116808390937762504352682828681325912,2387030107042054009230235413850,1312271049091154754894178213048490157550939,301058541290275639657803101,10304662511008142319449672326229342,3783299521305122719464814521697,31731660751601301826916,2109677132153243793020435705193,36602375933722696133995,280504588423245939216592237,33945864616753132088688,36750364191107796839805,218840516320954376820501886,36454369571815103016320,2109677132005669840430759292289,90258610044997578042521661244591799730719884717442,5068892913094525444709031683225926577268588901523222532211559703129478,3464759632358610107191882316229765061241307368621835523128049907150318,277153449228913363789198435318715559412,206279396916002352923435814806223148722774959365143396519967954464948181839358,9991583278145349248737272483405895505871154687]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 128983549442037868726033409258138899057608408925926160150094108774373889057834900384470111285619587379020988758881200080603829760589672185455260865761232371431766421171710954236028159583548935235301958367448122015942828469236980364276141005600865013140932502773576355284917824908038565032248282770339754357857188462314606292120845022899123203255150117889996553153591232852789096129245031425382200348270849783888587758436538520796398924562023311972147436975904165877963056323612921504842883618207667880603248950632215588351294747415628295592835399936477344336712566619801354505825796989832763341174278751783095740874410039968824244586631321681409968585392723817319411609137812996384155613499314336503156090927122829450951330951509593457473497352910557763749316341628749725828218874051002078230050387674573871094125337443929204173931061389513968637388474395101507700070887058058291306990376469964382997317922025426700505086442318940437933832370990721109197536849397145212515028484193204429259402962163677564004375759555908246025484209768952888351473863168238806790898178610880810725204673541115041100640447489567854182293775595205412618099061758536799741387241989445367744110235696753240242785146376981348544248453565196092192306891128817683849511131990031450220624458067062896041295835954467473437003170658978709562077245807898764732875246647380478372372881840294230782910200417682499021719057627251245079055692590976170189741580391444833081574545742555858431714541536745136732552756095670572077284869345890157363863421619121400326175207710506861297880766007276262099344959566400110630780514613336879319396198320276056528545935929029980972218051106756783641322345629004786044429181886936234047747829224195957504406675297013977712020631177944898295890529082785230015135446928703629622658465605339578576833873150106311017448315420366661008034022226042824410522007772104518510073951640185144157944563391117564918588486826832528168842225994655346575990001746528249581897997560979848231840059842130156959522865892549123157203820501684794184522821483784096890589128632532022292943744200751111053164472188349894606453254436650080564778840270717452457863155210891352000550143182183311754558119060746516645469600288153082495359157495531203306050501474710038883597148855754353584475494744063078906689137578955357304163389209157299074149053923578160651271867391706202659107312754865531336781524837269676651890771785167408775418794521665693290088974145578539893224360954632175016994714638188345322912191288631520177680948305655302461910859831170462882183620953819995455411434970461203999490322801034977970487404126652730635852517145800904470074712636196692565762871270947830694829625946334277374632287014141271450331058985954195170997669156365458762210954634596140855588822623062036183047834066490765778367489112638088105892111326204336122057174893103046626760521354163024840097983224165758368377742523197079997834978045023266647786380968672065263052551488282442682097566396345436706099964188869369730253384966574431048310485900502828058206)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [19554055420979125922141711228612116,1812561847628342134795824016961,2990990087325772395229620809341,4314014406414307530463836025886306099759562982823811880029323646611081,93912497986338210402956152335332298478239506902667,34536232493501968690830,19797493857452180284992900574359193,28383000808003156778158337913727837413870026368255648119396884445058182834,3464721778320697848896281528238070798661534181672633622113502404423347,5709682305021128614982271691762444252172267188,3109815400085126236027799711415,64482214517932279534014322887235009916750632089169926948794055,160186821959136143689928186905718828744,1312251110671217981156084782049973125394121,160186822008662208479950463254288805585,422939670205172299868897934555425691904194746517399628336023350998,10884075907328838984553030326878956021168877272,8207670698145185939020286373785741442686004956,92450862637120169521029279539298769192039320792812,8430683597971838543104213350704186080671706863,1355848463680844658961299961996841650630388,20689870351529031296104347267378933,20528155833606477321803828464332534,270832296386490006026202873,2416686261453080042056167862010,299840168900026480161599227,291385511113531983544594172,32470161148235592412928,103688871270330494156684865826114645761,297423793991242603572080387,142243623358560248810873868193979313924,257525109368818199826411273,15416493386689754228425211498802954,2297874244812247170029719924491,10883961592393515097706279592142982063202381584,27009258244327043116818,256724425065221414094647224883582425722271647367067067164738236182,17282405734701847131815417668841239,19797483952722939948142266596339482,57004139701065954436600491899398063528179489713948,5068986693193749919221807905978939247079094284745729821707893155344167,422944692793911712598140577080624720988066361962111716813777547119,51629064364385466521159302498794385694287064701398371103813490,1230585336452206234339312798061308301684595,281713513450128059401121653,1339503610007627072013936595973734365278080,84416120086082913803378940003683938178,25962128094038380723412692422668163,19554540751509311605317557690445700,3763492480381408793662777601926,33650680702579786297226,257527913382010391804915595,156867727846895942080065479104049065872,160190797390661129779300719246875438995,2387028893689268060276178300821,92084595040049269817206781868190444967569830752159,10385851615280202795499763614625696,11240795292974764084876422234882564359558311846,51628990804595120453582108589382441661192799927212770786684893,51628990804591831673473803472100701014762981744306915925438458,310731571484798371939364859,1355833840712389157860185403364994873962495]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7522484569341380220125976641835400579173528192636380564193764737194475612857698454590037174692790652675258093212743096815869496152413682565236156825650244645215804177828041720480773416391078297689691131320375825008718508376927006412890888281813848257596605358311054743350313578365560043038219482457044032550001523441670216811690963800340241867435235795408223922374157738386265855465295086107057658264207935242966264051105319597620072038370809225440617878706240149818078123833499923324094353252198023893657111632301046337725317512064061931328996077003210349907937518469077954395264181551740766692251074129999594280204734991054414845511649557174280538325237377170696925345059295392519131461235026011306019035740647269130521130250769992147402014845221974887290007980247277322294029323367542245371589004230714002806311525721147875684275951313995475955583107487726057355759043554461453470384576935743758490582354785279198469475009737737946998107899287754657055649091662771715008724810271306739497917829319614279638181744661442058590178449783105160371248930839533362701447653869097166374052155646720830008954620055596649923050791439481851706775622362310457794562141335957890012477404475004782547951804191393950125382245387987240346566157117330667979029145373371940253858468621425304572929632419409075445150225173515550339063548277140023650390548960696087563023101226373358205972651303024908054698036809021279110348190460076937302134919496480349810945818878086643802882505186828353334216340095808536529233530903074551132525842615007737297988574396191993226478427453201895772367414344383069900879772798487585274763395394056113960535157671149940730239212065886314923741055249196648308034407404381639941727118670422257529451670988918144156765891382584659365339971247419518987910616292853130076905971003273941357419719508993981206475636239001811897167488995285787798684732794479660527085363167546418554784129087764078420323333451226367690270223895575038211592288138277876786623183751781519469343597651449336212240387429577600630724259020883762480330422931732663233670706215651347551401262731577760463242873863774458721692583279874483002116393864888041571741034919445154868488626527587317988577933948463193383908449379979848011426149626802666189741548382527098577458208177454900645632258964921498824410558711938485497235236198434937061314158013858759573037234725068946647023313831264479553803510546078291625305325013429828832292016716672518906647301347658147750760855549015503972207540420927546476665478850863308438458960292430775925463330870039552142266733756335463291880374050041788758139482790315458030763353270047865116966067582678845842022791171327837796765784228705450165148905111237036162245446212744050183745886552012402922540441452866380497339621889827735677840280214847958172597533209208779949573869530667868613589580897779909142805814960872287465944018365325764531281176374812874484545292450033612565281910310729875079306749840633754091182312630038083799421846457356081613787359438387961560064025443108265933242861961522357596055080742756270054793937512)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [142906858063449837732966256598508777522,1812540086520867431428037423155,51629064364377793236106337565777418835061190041528421116162283,20284846146524433545214508183236844,150217936578627575269983819861901324528,5709682305021128614982271691726413256130048242,11240621053782447811093171328805146005700260083,310729210013326560965046532,310729209580980996737478917,310729210085384155002974470,19311191453972049745166629358940423,214004812880269489132679432,214005698323985027191157001,308311357329262189065679114,308311358410126099634598155,308311358338068505596670220,310731571556855965977293069,214005698558268983091278094,281709381379455548461560079,310729209004520244434055440,214005698324057613212201233,1399410589633207689896656484250169757282578,310731571556855965977293075,310731571556855965977293076,310731276336893192586539285,16308879773406439554280334918824214,769334106730538963967820837565336625295048244917580055,769334106507357284087256498412575571518921164268122393,769334107131952377541372054112979554202718752025227546,310731571484798371939365147,14848516578636869276147643461808412,121639047822096752981708722258123305245,92450862593532789291481163077689557267021722169630,133602343173076241133681646658000924959,152211535163591127849389467253307486496,121638642104573993119220874772873097505,281711299840839214254928162,154205377157260037259005963043150377252,154205377177074333361311459647379353893,154205377038402077009178565509005586727,121638642104572784193401174363537813800,14848397721884069474771456943337769,121638074147586280375214145639348580650,121638804423277988847380559706566045995,28383000808003156778158338279237002207154296876552383891224660012455309650,93912854798261386892926416906824660852023602590056,154209028357472142614161265270209786217,154205863954912074556499510133024239986,1339513576864816123311208301865100668449144,628659079673763162633834248751207851000522055731429311174516027780,5591178355096808032047832556627817708936804487562531844487,1355847134209004350923983900707865578320272,1339503610007627072015264815574843013345687,93912587189319004525666595925119616000067776688536,2069068341045964078056672929738389506109850,218839483141150066235814299,15173054939335924514965405270159775,90623360946338500466315861691114514625012232499617,163511271291118902776938442394581217698,2416723743319369188481472016805,769334106819741944761943330131479498385641690941501862,422945897874806352552162243782167592730176736831697025843724169645,28383418782623998770325999637120481801299440246290222045806061061176963504,9724284714493036785741725800079024987686449588,15603949470244251073390651381636127412291517162502037472894196769454677757300195602878,8578361953813580315490887453409293281016158506926764254660732575869266640207541791673239563284991]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 197899847238811307962777094012861154342026488161407206277948063939327191850209660448059547890411024275688377109335251269915285132364029651805127456315921304119419781346500285397514798246593996752528032115659424141471436187235057253148685497645196926371021052576807948177033952941566683605257365569945429452054703585317253001563818410436945708377541789278646614637750537646349746916474379604746657456617683196239902237150604418238482250315492476749017979120466675965908591197283865290142746459022785303089817235034993737877016830032020232689064296420687766887119078125076867466766109286167454453446395297183306934149295505503074240404680726249780655391416304247199650369173064643190231705364275418535615933696260203078088308402055648733400135220543601598231014304015088768824645333080777589388735020319073080924807039052577563046354703349811991789448072377810340088961610623785674739395683491232714078148914457630464387334966749159292005753668162221272226187150087109250866349063077479356598183095777605640922383647228388490680108690459449199238785912661431317663166955907719773707855872573829406186644704816558877765381283304099472541768025057148939608636497447041342126786905624761798804412667785465375380570239029047692103488098840334083748018761689699783282793288925872570437727601892640029921028672241871845401841513211086465898854086130617848135962007097821017754226768299264663818691106266249984244956486028587721064196671771826469161646542514385894745639921747720410185108343724389151198332697692020410914217300172882769309514273855714439537249863784654587064748359825501516297086605256419698298741488014529001638506158504601580203687853214769600091636730893679876528484038328026282233981131506328663399959067662950889324449613582915641490862138511850484166821338819405494640113092716585999235236575225611559403371724481003170646592828420985127958801405430207469680546741288243504012931428445104429484970313325401179582202043316635536686224782716802569035095402483813042646820809700043251789215269230600037676450643401230327586826101856733335491795738054809237558380516345714802861692721438947537010980016866863162180592923373608102373330994841794927744728103624100310379304032904324948785397366877555774448007493897930542335982265625699827267789506080073274115164125696161303626474762220885348172927230780931673175975617171994354559167198377236236675131119791177384779512838270021447885146915450864114668825076628740758953907877097051584052695653645471434251854033099916467500501932676515429943959256792322574771073902733174248898609289507918144967397109267219449550780935879417216810635546834477636765806563897990251344958579211934234666696950779358059609687618901433149084158033041658889663075362607370734991555357687298053700626530994664411010101076998081564936580584416731631452497339955972218008431060566873761528706793148700348282331627948480415230395193490103801395096030144789103817833517087185954698402638628240981262952516841720694984376746676496044845025696764604369410030661232887753894669709844518394343507487995831689319315405060205643491570304556413412924706923506718)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [18337150461258248916294375022932752,93911471977831183060751939280644260565421386511246,93911471977828522413824303608983238925388075643793,696982703330798934585419044165379387536276,14848457150259510090639841128493981,14848397725510846933542758446412709,3464721778320697839906219447769207280127221565610800273118123841696681,22068054008985422447789486073197482,6302376021042211088379255592625677986898641441056583725997,188614860848215382859592622,418008982468274797533985757798652536225575194339436506763062293449,6302292200999905396798267033386388584943276237293985084390,2103086490134220264479580889841573576420620220713743909943339375277055]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 21325783055078528365836932280318594663388242565287278481088120946469800295833729996117293403119860716331031728888433402530505608056038364427200621193581221560040148441067288586806100518962805735328323924501962771633642885522104880345596599462798003641485333728182276738779891151572161036016140217072306657598935679424490249808901946884526440343791492576669800830551752769898533933541070669259264573133877752005356828583692113968238813180606245999767515180295009334891475403694559669743142779038607843669822076909751912833917692870205400443462367363905033269135874569978872406189900136129879954709011900232514533412763937155995723994576099613629382248046530537450765696487677396250310662749239863101716306883738907580611487217631075537539287653943415194801320379673295635161534632995870584377930359599681835996276208582533391406277110324241037311059742784390670908428815169586701254067614101724999110771004909723644575045130581372100592945340214237175804569259944724957935241775182599072790715290236043523089444320972315282477194515993099117793795956453846045539067333064798413319654387144226723541981614460560326386175146657775350439408628863458886988516405855704323510684171161953733803520917544378485583162673770792163905361477327413742060362628419467726393624607492285141062115192969415230181283150441778902447647234561396790321853271019948525770869597637908441248338287693828265974854918180856467141747759985185923416573223899224581621955715764392430950188616303992565400769597169847949865219508228266762211386643397488945343858860109020253211103828579218677449883225522098851731727212744477117566711931183627901549996320601880046689435813547879146023209591408261890680166586044789258235099042734329426177721355183194469883364116621557727246261429415366474892448865666659117507155596979455539680748205752962961369813333998316174426437689820567377235260031934069502888562783019997585282581752538916049502361601538103264857421991474671504738118808675654408187733108601112630164659399705436376670695712420716007719610152296904155918729766353716400144032225540689460247493620064228489169187705138903432066845291147242068120640873828706143887784207470126087343489979800911138794275634885372018316066636174974123281048621704955482086266102927639345881336430531384622038447171317035815735603689010538823123445437978904541016998852836179210430153121520127888776248268544059315562380777441318366657165035023824217896538358120365753034497094922206872403982870176475224458357088900133440954547958127600204638176123209003540157241077599700065838113693842877498962787317362229963637358525840025968220448044504755489320137869743206715877238793567064315170162526764102581793434494149278693803143253498149038980247888651139864075446819118808662262937054883050050332655578039928288984870888502764930721120351985940)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [769322778442371255615022716293638596561501580180731003,296213834991799473751569547,18580846421901357319646277689816206,769333010381129283249420848718867550151977189487031440,162183666115882037045445195670645257533,1361283676712061772126766497270489234158915,22717497208995884089878825501668677,6302382007352917639333694727998444596583529863426211722566,93911471977828523874593644269177251137895749530951,93911471977828522819908346088216208707267857364296,93911471977828524361371437273180723273839791715657,93911471977828522414220501241363230406106896282954,3464721778320869575209692887824896019883409000579853559214739884488011,11463802731668520802468787061445277009121785164,11463802731668520802468787061445277008316478797,232513542619161859723360253674864611828509577506601997656614810368960291976570,18580499760003845741785634285958608,6302292200999905429465373283775347393378043599382322755035,2505811899652295154896078779868,6302292200999905429465374257796481077427238550743733384671,51628377710591225545892755409428148536259389821045223868610027,15254184585004086114337955953653232,28383324380021116813967392746796664460048484620566761042997772651479217663]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 101934402652794517933986996252671628957847372563149526803071731452801247615900228339472453017480334896355672383186521785643167724779531309111926185384654123616099883288493538784378408394306308832224714703537891272025182875100013980084391918033442951748206847035121945775242691462413340612090455154602431785071385760908255057055035845703059811697553535449901743795055966067511744520138814404150173214059086551002888503295199730778079118205755475275305713268508851986128715441820379679643573965112709397661641541479683795153538965209233044359017305437356541265988620340999326461666617943371487509299437115629706313515055115729321153819353374480959579378651325998582510447932490081472064476825198815073462209447158075386200703583188649368730801921524861369146902141796195386731792013138222138365001689732659287673694856178934432963997820811535198998983669672890711612121864780444015207485466635390062215467224124127996816343816370352297441693805916248793015400120094027726042561945493869817877146907637636384730379561345941715569042855626992368518008134557340272205822149160466855012376103518362042210926206756110349444034594809409742531765529091926100422561087845054501126583380225881530340983919734438680820327568551894164502103815640612994220512621124715784522549002101932553422867871792670693889047261669800771519621117864239427443476732042542241295993627855578773577330851600027479205064587989875241981811043851714693565593153702710790976060775794610328355767138866984025981849015881059047841859351025759788336811876331984135975957504322759067788895394741208762396099760691662361402591615702762971578758037075604382077297668696857732470665531123619003521487594350807319805125773563097681180798815955699151163120278878130645821933651265070164780957420601069538277583872500661913115282379746479793788498240062486751605963245769538405505229479896045932784447660093965225632248689988310574522794688020483280582467838104708274344070138211855964775088056589811105204338419567021018410110131320519260989646906392964137760298221538054734708278115324212494995116590460899830465848366872785715611136927465128069154505150469314788479200638069772027917792865636375608622719220796196462899731058031919886008869650446952478856900312943405795296512093856948952107050931345498776067657472389259023104030457508526782809455379006244278474022251580347734480713944558905320123604977886752556373060414355165460538488033032067996940039838903919098044515369271983898825743166179863886318195682098564599647842517901913708941077717716055321439329149084634426721742051471510499991077912125575788603937576822619512105353610972006003366963100309499445909226481737052800058456922827306919398085207384621039596911097217688941568976028466843377510850115547778972687854206470508575841197821727594773281146751575946334360446826624715453470277515636195548072866256726362953151997624800855812474921113556289940183019019269033128245852014346336132538567536)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [422939670205178287641373737213707357219592549643678311497688037006,1257898210547538438770956187279,310731128745075759460103827,93911471977828522413972913233506352535900833855424,93911471977828522413824303607359709258725553125313,51628377710591224430594135363611982561166259547838113290958786,290413231791265024492378625585702551786665553473667175488093262354961423808451,11463802731668520802468787061643461782884202436,11463802731668520802468787061643461782884202437,11463802731668520802468787061571404188846274559]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 50358891609858084549658231467507523075981309537488239943376467892889834518908587285682182077165378072951054579639624074097941328600708572864480382513814387822675714379678277428382953299651919053183826401555564093361806104641365905581293261996193109111054803950705600995546211390735797174980925734047630496979995337008308551342786422106601633150391143203471245579188802806808635510815908426802444811420915982576707277574970604112797405593829936919997853745510300289576357837319322491356194253165005991639757823244743735455451238524432113356238348789350529549339616972454936295085391473256134723616312491730567491819000566138644966263394574696263675665566742272997982409315295141016789116317526722688945036115695206076127592481473890929828419078248069424374277417938238940666930756117065303788865196793061510977486801828271836084940430469543333750404659376791630573602344511144506241886711802802116273744328768337958798709112575884948552061218835638505563056277027920080202927616738686182246152944653121421133348868666605923255580062121363873226719556922221442795316940411601947968382489375367187605115342894070113031451877343580035029077591684964103589098165400272659208187183437374379355417481879932401269262651044800309805977726509290538948541114688040452677709999670118448474336920748268435289092114380801054904043176229138865144615590998302940536680987112084063983852208727048282595068372457939572088661401015678937574204360722448290182345006341937690584000164481508308749534570404011664815925545127690908002342562854656482420174905825140895027972896129694577348516503588447032416216044500188161316331801201098112025209813431577364262076713345636261245444230042826451637812406047563062298542739895947407375952699803219031860776249023920578962482121612529033425811422906554073833671757702943697175303101578421322348850643367525783747612989526821566295619615379442509158078920422276336349171407876392234190519292660147881408999579675236755442680982922933770957445050569528707324408110561573662905352832013712559000937539828839495414936535910789948081598217103821575626097894145295896049658740924544647401087281608009627891634877231060307915614410365573184734671654579815649893550186415812051683611218762933306608721298231364167638508051031928310192858735555081193580157013967114245315949230888435295301439446387872566862892811466918092366071044762657819771488138754891260054468127676577212055913176922622292071968205824603020905407784874054688224081776269408269693299774088499131884416209167504631532318173344773962668683254921857655089834846163479598677906971361211119133122091667519789185878136732472925888379339225820196786615058225980091392241894049685115527170453924668347789361264334042295428761201507006108541166558588793784943782937618586738685783134097485701681562143509769624770646800638457365613718709124321905696014360626770464592444468525838267113613491432815966869373)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1399389981893129980770115608086581666003089]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 146 s20 14336 (Replay.Compact.unpack 146 14336 1031606730012728047903204906967079815130738751963047454495010462502751612115240447811395928764646978712180638268135547451381324165317919409292879536245628597213873058371965490145486354553446775153059232813392653339437745189688475395187467562762448995416207341258149088926667982821529757476626166744568481917221438635416754241564021000765863840882228890413450276385115929611217240037055237475631325890416957293554260650224776093376000283460569335765953382876999202466488798821910960432124731707880506709545636137730186079717599463856242770500330042519155385660193558178070277326000855953194873947919278827877895563336947319715815005626801672003040692048012997487915815818611330868085158335052070101205725298680008413282115154442358619942891300214834952373595790427381784053150125910287873235603369388457948295142531396722446)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520595442829027730227936340066443024400384 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14481
  rw [show get s21 14481 = 231584178501592337520581971511847782520595442829027730227936340066443024400384 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520595442829027730227936340066443024400384 : Nat).testBit i → i=28 ∨ i=40 ∨ i=52 ∨ i=65 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520595442829027730227936340066443024400384 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520595442829027730227936340066443024400384 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520595442829027730227936340066443024400384 : Nat).testBit i.val → i.val=28 ∨ i.val=40 ∨ i.val=52 ∨ i.val=65 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
