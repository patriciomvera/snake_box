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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39034206347267))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 40133852209157) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947)))) (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 112711552868493) (leaf 7526974222789667537028))) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799)))) (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 79724190736521)) (.fork (leaf 88520417992841) (leaf 97316511015049))))) (.fork (.fork (.fork (leaf 114908697059465) (.fork (leaf 114909770817679) (leaf 88520417976457))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (leaf 1204243) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 83418980840614172431630340) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015)))) (.fork (.fork (leaf 17044108140563) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118209782161559) (leaf 100615985488019))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 31337759301641)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84122774184073)) (.fork (leaf 101715094462601) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822186296669536392)) (.fork (leaf 1269787) (leaf 32437673631771)))) (.fork (.fork (leaf 32437539397651) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120409073868947) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52229017165851))) (.fork (.fork (leaf 105014166282395) (leaf 122606352326811)) (.fork (leaf 122606352326807) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592727) (leaf 7010483411371519295630)))) (.fork (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 18144022470681) (leaf 53328528793629))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528793625) (.fork (leaf 18143888220177) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 88521357598865) (leaf 8265006124671624773784)))) (.fork (.fork (leaf 8265006124671490523280) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 98417499201667))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 95119098552453))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 96218610196643))))) (.fork (.fork (.fork (leaf 100616656707747) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 129205167038635))))) (.fork (.fork (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 103915728511147) (leaf 103915460059301))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130304812916909))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (leaf 1433647) (.fork (leaf 91277957943850287122169894) (leaf 91277957943849737030778894))) (.fork (.fork (leaf 97318524510375) (leaf 105015240155303)) (.fork (leaf 131403384971431) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 8781505959783715651750) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 26941189365777)) (.fork (leaf 97318524526761) (leaf 132503030849709)))) (.fork (.fork (leaf 132503030849705) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (.fork (leaf 63225878470707) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 103916265447589))) (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 101717107859607) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 94298575369917379513745432))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94300641436780481776877608) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 138001528627387)) (.fork (leaf 103916399583387) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064438813))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 68723570745373))) (.fork (leaf 103916399665325) (.fork (leaf 139100906021045) (leaf 139100905971885)))) (.fork (.fork (leaf 9298023808194401632412) (.fork (leaf 9298023808193998979228) (leaf 1564735))) (.fork (.fork (leaf 34638576148527) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (leaf 69823216607263) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 9371810785588751483038) (leaf 1613893)) (.fork (leaf 46734412161093) (leaf 55531042054213))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469))) (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 57730333745223))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))))) (.fork (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)))) (.fork (.fork (leaf 44535388921869) (.fork (leaf 42336231399437) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 1712209)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 8265082710607389065360) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))))) (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659)))) (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530389) (leaf 119311307415701))) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232775721031) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526963769431) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 66526426767385))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))))) (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 68725987057755)))) (.fork (.fork (leaf 53332555816989) (.fork (leaf 51133398294557) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 139103053766869) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))) (.fork (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 140202699612375)))) (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929469984315408416))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115)))) (.fork (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430971973) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 128108474425509) (leaf 125909316706469))) (.fork (.fork (leaf 134705812644005) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295))) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150634525732254580904) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 59930565189677))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 141303419347177))) (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896979))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 136905641320677))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))) (.fork (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377431) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956299993))) (.fork (.fork (leaf 141303956185305) (leaf 9187586568371679461560)) (.fork (leaf 69827377979507) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696187) (leaf 67627683373115))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224768237) (leaf 141304224768189)) (.fork (leaf 141304224653501) (leaf 141304224522429))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358887647) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023808609) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 141304359002353) (.fork (leaf 141304358969585) (leaf 141304224751857))) (.fork (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))) (.fork (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3457297) (leaf 3277077)) (.fork (leaf 3227927) (leaf 3408153))))) (.fork (.fork (.fork (leaf 3522841) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (leaf 3424547) (.fork (leaf 3178789) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3522861))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3522863))) (.fork (leaf 3227961) (.fork (leaf 3277113) (leaf 3326265)))) (.fork (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3342661) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3342663) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747)))) (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3359067))) (.fork (.fork (leaf 3244383) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3441003)) (.fork (leaf 3285391) (leaf 3482023)))) (.fork (.fork (leaf 3424627) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3539321))))) (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 195) (.fork (leaf 11275395112) (leaf 12080701492))) (.fork (.fork (leaf 12483354682) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 16107233392)))) (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 11275427880))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12483387450) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (.fork (leaf 16107266160) (leaf 16912572540))) (.fork (.fork (leaf 83572547584016) (leaf 92368640737296)) (.fork (leaf 105562780467216) (leaf 98966247473176)))) (.fork (.fork (leaf 105563317338136) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 105563719991326) (leaf 98967321215016)) (.fork (leaf 105564391079976) (leaf 13892911144))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 138549740404776) (leaf 105564659515436)) (.fork (leaf 105564793733166) (leaf 102266661453876)))) (.fork (.fork (leaf 105565196386356) (.fork (leaf 131953475846196) (leaf 105565599039546))) (.fork (.fork (leaf 131953878499386) (leaf 139650460008506)) (.fork (leaf 12885549120) (leaf 13893107776))))) (.fork (.fork (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (leaf 16107823216) (.fork (leaf 17046683727) (leaf 123159530176596))) (.fork (.fork (leaf 136353669906516) (leaf 136354475212896)) (.fork (leaf 136354743648356) (leaf 138554572243056))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.upC 7 1 [5, 3, 15] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.sepC 8 (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 21 1 [20, 29, 5] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 41] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 1 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 16 2 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨(m.bitC 27 2 (by decide)),⟨(m.bitC 27 3 (by decide)),(m.bitC 27 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 52 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,151735020720139,46182978195468,151736094461965,310099059052558,327691245096975,362875617185808,433244361363473,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,332092513292312,340888606314521,464033908625434,340889143185435,464034445496348,393666775060509,464035519238174,367281180872735,376077273894944,499222576205857,376077810765858,393669996810275,499223113076772,499224186818597,57720213543,62015180840,62015639593,62013018154,178140481753132,230917039886381,230921334984750,459649822396463,477242008440880,512426380529713,442056560644146,477244156055603,459649820430388,512430675628085,477242006474806,512426378563639,398961164933269543421546553,58794086458,63089053755,55033827388,63089512509,63086891070,34536232497912903700544,178141555494977,178141553659970,169343313154115,459650896138308,486040249208901,459650894303302,486039175204935,521223547293768,450852653797449,521227842523210,521223545458763,25503961165,29798928463,32174977212080062009424,208931102888017,477245766996050,490440443531347,543217001664596,477245765029973,490439906529366,472846644777047,490439904563288,543216462696537,208931637792858,490441517404251,486042931925084,490440980271197,490440978436190,481642737930335,34536448719079703908448,543221297156193,512434432610402,525628574109795,508035312357476,543222907768933,525628572143718,543220758188135,244120305373288,525630184984681,521231601340522,552018464051307,521231599505516,525629647851629,525629646016622,516831405510767,552017925083248,31947657329,33021399154,31409672307,31408623732,33021464693,31946543222,31945494647,33020285048,26576785530,22281818235,66311590013,67385331838,65774129279,65773604992,65772556417,67385397378,66311000195,66310475908,66309427333,67384742022,67383169159,60941766792,60940718217,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,274909317206159,274909316681872,257312835670161,547622564827282,547622564302995,547622563254420,556418657849493,556418657325206,556418656276631,538822176313496,538822175264921,538817880297626,279308438048923,266113760596124,279307900129437,560817778692254,547623101763743,547623101239456,547623100190881,560817240772771,560817239724196,543220758712485,543216463745190,279309511921831,274910927491240,274910926442665,279308972953770,270504289996971,556420267085996,560818315169965,560818314645678,560818313597103,552017925607600,552013630640305,379611858025047785011482803,3723878398533908715133967536309,35421892403824187412664,295012731564574974149791930,2525699939344351588941450088636,295005647204103767823323327,23909610725211147210946,6174249155,36780085445,38390698183,40538181833,44833149131,3490025677,37853958351,38390829265,41612054739,45907022037,129757137703126,129756063437015,129756062912728,402469848453337,411265941475546,398071264547035,398071264022748,411266478346461,402469311058142,402469310533855,411265404080352,411265403556065,391706724319651455163306210,31289353326164871090403,33650536567599693697252,33650680691583862575333,394124871286943072905269478,33945864629959086248167,191337842970856,200133935993065,186939257491690,472847183614187,481643276636396,468448598135021,481643813507310,472846644646127,481642737668336,226526510551281,235322603573490,222127925072115,508035851194612,516831944216821,503637265715446,508035312226551,516831405248760,2525699939344351588937154498809,110874169595,37635807919851809476861,379619974628471217820340479,257527913381994995692802305,2079965361398734984301899256067,276870726549865660946780421,111947911430,102821105927,110876397832,20203726429766389912307142815322382,295012141304800008190693647,114094936336,2476177510334555939557612818705,494455678061052546466844947,23041778044314926414897535674814741,2416750342639204063090515775766,295012731600610359648588056,2476177510334592010144664064281,116241895706,301056917940763964056211740,291385511383846930658562334,20852832866560408377498278493196575,278084965896596592349352225,31288614639056880046371,3268312835528038054057002471717,291386101679666085457367335,2416750342639168027681126224169,102286266666,113023684907,102284235052,2436495720376259463441191375149,297423793991242605182685486,308311653576219430940381488,28042366043830084112690,229723062631056051436032307,301057360662582140735721783,478750269027835068952154424,484784271504135513069195578,102285480252,3819501137640591678,295004909280271238586569028,308304126367774272855937349,2525627403204806843238224007494,113022505287,102285087048,27747218134252147839306,3783299521305122794240196153675,470277161668759962972721487,67797605706495997883648211980384342355,4139789973480088190715560038740,84567036246,27009186215327559356759,3723877189608053071708579172697,461828407236833154376339804,10304702164991478401066422056653153,111948763490,301056475002715806500065637,10304702166201142054406405964435817,25475914766627096899847914416869738,37192671763905632932204,111950074221,37634727005355653271920,4169529558678970041954773569906,295012731672674566863458675,3723878399419406515654096589172,101211345269,2079960525695456527984223687030,302259054529800367040696697,34536232493505190302075,297430878405763610013012348,2436495720376259463441191571837,2466273982050450724810612576638,36749283289814641971585,302259202175839138057359747,308303240906033336071000452,37634654943360616010118,295011697718145550341771655,302266581756288516842918280,3733781915305984538622387294601,33650104160455031427467,3109780340941191454815375233422,2357267558304590876233798455695,308312391481982579375968656,301058836456188620449812882,70456386216624323759461067773664432534,23041728506159402222755218484400535,111946928536,115170382233,2436495720376259463445487063450,297423351269384840449135004,461828554846790351815905694,3367340786149004507199608328607,30992789678531565930422283925426592,3783298311641415349487571767713,3773371812585659403319759999396,479948568225676996370370982,301058541254246842370396585,297423793991242607867564459,479958604479581744309408173,400169500385016218778800558,70457359891139638563532955323616924081,110873776562,24339961175909507221069350174233011,25475914766627096899847914417197492,696982703574227489305465605738508566008245,308312981777792938081489334,302259497341767518455140791,2416735828444972180940004954552,115168154042,3119720129029576518541408604604,37635771961429442105790,2436488466673677722497690833343,1257898213499594034883698889154,195868859424670205243167171,227305210955793596409876932,3723877189608053071699988222405,27585315141253940271372237661835719,276871759909884336914338249,2436495720376259463440117633482,3723878398533908688737902825933,116242878926,25475914766626949163759140548284879,28558900489821458297999871284515280,3763492480676610742045980365265,84566512083,102283252180,3773352469772257303686535320021,3773352469772257303688145932758,2436495720376259463445486866903,2416744296976998106867177787865,23041728506161468258095874416710106,30506011840789780536692826153062875,85080734083956028483959120700346536413,3367345621852282965716307153374,3783299521305122734857977958879,36749283285420354081252,2080014525801965732134944946546010033033702,3763492480381408725488492253671,2466271570988042082564615311848,31289353326164871647721,32027223089113253712362,3109780340941191465814249509355,3763492480381300654490599133676,111947452909,36749337333016075899376,3109852885197285618142229107185,67798417171261757632956485501488140789,257527470516024240295743990,2476177510334501825987165655543,305885979580639835958940152,114094019065,295005647186089369313841658,302259497341767517918794235,2476107384224474260752938897916,461828554846790343225610749,2416716485041508486718147039742,305895129273795583046652415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5247810887975271428108384365636083399563659954268861745646762829191355733359364450281800726714436956180413086491306636842492178905081444294674379255225237556782950356311195457601344493586090823620374885653739773350907629916489942455201582931003571561795750844336644495261621843051201316287267159405786852250061761163142869119113365878856919410525726658589759196706072563735123422328894372702372392715431053302518575652552830003780562106917514829028557379706361459681372276413290387224199795358564051065755995579557634750901289646600752061216066340534028693421429256477129548703683836642702350417106598952764784927973452922258998617713843815297378367221321834755636878303944022071264934904719705808316724998912153448109786719189918699445867876405391866581553523617061775598251633699057366865735484449030422073873342947881119310954154086549476943221857877628383818644238843899755066135612878343762352087633180808806807567523488176208836860255346552961971772977688534480779145892360626731810867107193906229592668513127936961490466387904635438072670953507988954087049404648589624257807233194260149836180840169413100913614725452597448981186935251599943184285249074183990611188139672421259299919815706259991916987575017233697528642159311127422021211082826925967559429894060955824168498469859541493337700440338524801042928305957508933402510120613623981133605490828681517595844476984949069904063142240761463281730097039487642570847494077479887467319174818679391381131151778726762840827755509951348080923580148311248185530474752588618003487153688040040488306200666115749282751649812770724476247963824869520354892845812110901730983171617082264870131425576806230112798610221353062588007819949630134040289533325796042327274897252308644725495267298522212269831880808746023288559467248312843615509320436739195896773493825214132513564095009717230279151516332201372995685354438859119468482011684432157938444673043443351680050845236101421324748239920364427284646473646570659015253279184610237986698482591092176177357071006340172868747170028544817283757135448288850712543489293548091428303812695290606830206159645191389501762064863685977096801183609548806752865730023568496341791550722144885249811590473817128442209542284090519428507491299370057036282154208472136075467378163000472177492642083476187692710980755991749110914448209662716082512697321403800279821074439143612220798397847344600586720743937427393348371119373694292519563237056702713280368882083265520009407632423200339631535871730563620656645401303561800477004851241727854847408671960146128379919381308226902902713265587807130498808539509242311608351606548430377247597253920986390315865834508469871245377908189325215794317920948541139645854086432411615869913022799268675858029469432365989366908447299215753152442322287199420534241508882582821810509087689328475805506019162347487573037129375161458502896758721262782077198249351152424053088990956324655626698073813469462650941991009053635301289903962157470358466553959466383349378495258756777431807933340547365450607470807845410585613680304964102859449819789713546973684118020851979958371511227328425403498903641363097151694178808917798977515531603267178520957847409134738280783191688921270846390682559389223513433175699566856319257545857287622560653443930538497472133618418178728030661937049076791717473627024989029095365648620827720699760443725618982165391611534912215543808905792383393621727982883020258900331444106099056451632432031762730973884576961368877841528602525628870386518256962471516376195507066418960613747371046527994812424511493024563856945849730500233202330745668426179594071852014024284918969515463031061294258278295519090743161291875367151791157451786340652465277565668966238894337944350801240669097853733420625604543150116510754182664519067417654748747732503771047575612193051549216439130438406146766112556519797034073268740930963926921738303279156383001139239117484321780016486210324152176653057092349409928175743636757313323285440501450862192494143405734690428978984784957904498741476471508056846849673673936197690299144242236526643729480907371808723138384315432102888059162574304604688010968621611152851407661800218354292322865958800925397094533491026284782090369682878852249537537665406812999679212825886670613422355927449070782291072623298951384618174533042458153648888298808492670164829745339510506791751599689945994452389720727809451641428416397314)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37339633152170875228672,24583548243775866126092999677252103,3109852876785534289526578057737,305885979562621037255627276,116241764877,295005647150034184015811086,163514598081719703039442622885966909970,3819512132756869653,34831632655246777520663,1328621887211119427156409920999575716368923,111949287965,2466271563903663596975080739358,301057360662648111433388577,3723878399124258614864468775462,32470161148251430588968,232141207274246138462376491,454574999821002989960434222,379620269776376397172642351,232140471224095774313026097,2436495720376259463439580762674,19959772940113096557003625862894132,297423793991242611088888373,28337117550869238256183,35420667275173707649595,20284846164662158320711406885868094,166172485690399667443894345174160052801,23041728536384761322409794609123914,23909772878986988360267,32321614270791040504397,3783299521305050712447506158158,696981373615698460698393135481845781008976,256314707179050564649095762,696982703574187872805471228394173193687635,15416493386690639906371913330037335,2436488466673677744489534001752,34240472037204135481948,3793203037191682791817545257567,3773395996563116707419159269984,3763492480676610709047746138721,32026394321216353145443,459410703171527897864082021,276872350151616307126080105,10304702164986902995967419068748395,680637185043761743939122031412482794525292,33060384698677232177774,232141208409159846461411953,2466254643221995685269370573426,28558900523671824005096054224491123,2515764992124333326563903804021,2515784337298990773607721865846,2515783127635229254868411617911,308312538371322039957983864,278084522940520851268702841,2218658173032152683010557219450,2387030109256474025168583266939,2466258271770738362762127217276,2515764992124405432545580159613,2218641246004390540363750707838,2278072040624667082946726859391,2387030107042468368978693591682,391706724409732243803738755,2466254643222374073399976661637,3763492480381408751883483222663,188758245818256041771140290495912907401,30108185147923100734090,32173968282603196322443,32174472685761461817996,34535655966782998516365,33945143970446965805710,34535439789602838221455,27451890065298370400912,34535655962384952005265,29517817271173190390418,31583672463447323906707,29517529023204852634260,30107896891158669955733,36750039967126250623638,36750112020318482076311,31436639013189729227416,336094070185633119124132505,423142632894712303955415706,20203726411630141056451534640911004,308303831273901293110203037,253902021312832249476518558,297422908529495076428681887,308303240906033340366492320,279289906697023172663087777,297423793973223807016080035,1257898213499540007081870234276,1257898213499503969488221246117,3723878398533908730530352501414,3109856503562975099229216084647,2476177509596668168808595821224,454574852247050402700890794,10385831787687244639828752843969201,493256788495342665231176370,4159626037183951283645597422259,4090301392622498481251604566709,113023029942,4169464264581917168233097630392,4169500534422937317313139020473,106578023098,106579137211,484794898125908214825685693,109800362686,282920816586847326348251839,282920816586847324200768192,282920816586847320442671809,282920816586847328495735490,282920816586847322590155459,282920816586847323127026372,282920816586847330643219141,2317687329479453339226283119302,2317687329479453365614562579143,2317687329479453352420422849224,34536232493511633539786,30255578934535570723531,34682797512225863111372,28337333750042583896783,28337045488880106607314,28337333719256258319061,20284796639806441709977091107197659,2416677798529620899475105157853,18661797771563159662425473600721630,3842686782198348028180892357343,24795342688717003559653,166173459780896683451945461498086232806,20852704107499319129676703869440743,291385954105665107338072808,35569448322215824233221,20690375489098812383805601642189574,285340734711818994744169274,308303093296032159240262462,3464761279671095423616818555666262273403096712083514811575481368744851,9991942659529028068114634182123417767868634013,2476148492572930182314990343088,6130724549672256843581715809753728306950845426496771724216,6130724549672256843583045605805540976037178288700297057219,3819512132756706245,19554600181095744058267587171193798,91354736381896747768182635488310853066138060854227,1904778086644096694926727489816502537937991765494411462930601974328060277913719789,312791005416057855941562248940680026820480655574059174937994249266594048931443160660268585806596475551414049473205247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3435755601771501873130526810165072399687066839057265346930017167009863882902813617860672061980324726732319259296619900520218772461878085513585666662632438224121386674993148084224743098109770455339954993917657289738855067101429952336632019873501362476278577681897594663309691592980988721578947044550579445585510279764754589345370426662366370575500385359162769872797666387876387916675276860814909719329834780365631769702313526034056444190097206021626354229496127396699492523463660481495654092011264429518241839201230486330841200806766342135856249223305391836937934658399031522186539377584409424586987353962323162865920853122419826567067948864458361741276547255098028056498440669379857444051787745531262609491812133184197521613342998209558038926833498251001138073294461714358028570858087960060006654870582139930462527845487894381034024063090129232053647805946952626910017988641561122184310119423240542055252006528329919232489181944172653718000724259787633752827979913890727584567235360854531316959212529631056219095787048238283637754834481993389967121675392682697300072577832652377461522384585654024023855411164346959602450284807875893757934771868245411048635060292831313824785770593746968377223254161910139388163818233188162663553714620509401643173845416257904627493880564747474060666120365391030285596587568185112078795098752199426699624411537953103181440347599618577280413500082237599942181766768471758995302265624933096534356927784481419946282747086611303058101108005296362586521346518362015743171832513897252328645040183301497686239313496565205608567758111351801477235221427157333699446676943737529228365818927234169666836853311585071888642377622462955901459893596572422839792021801306547705313736823624012656966329549072427174713592927899468881003495758506768604149591255608679897135462732626514305854734222397239603615880850510058191929681478563238995097907828148963610716968891515206898866727942214461488895596208419064037192752552690447024020663034625713651199054168762350950955242639257640147865319528060041904286614595603486865325557813610191787996966524348460279446479518649737062334723329345572771251327185997677459556721173011833197372418639877995277048403175745044927879801680416022947411665413321112655308824636658045122091324008062198159504920197194361155031008423784113827226022086503245983404895985340416726216633443355411267284523797813313500183793546542139107094291129747065111774483500625191997979993852916611390279395151439662203962869296416995095609864955346845528448594041138206489312643585795637851023477574263066993845882625066702643741951660014021516189358058959398972137602732940520385239289454201072380508582588669590715707714502947063970245827377512363758573918492444449926546782067204546099898460268672275994711769345541349900088425636944142787328058561086817475539054809298878702632250446109573244891671161706181311210999552678206478493680738395889222034560811237611749689729589613066340855304825532831948304649298648753209197323480698964129253224264224113149355353238587038425878718665634785040115378821635383966051152956385126537827034855030844543124141132227626563770864930853102122465052411897272569095271416563166674505199728069212224532879729425603817661683624626708190850356037920238356249338960605946517583006881151188709595255544154029059788779428804772053727238489043187223543461106968140819848333318031288225539787054067607247990259937734767201798965528082446989103091194169010330754932277508121728139952)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4576066273292424287,34240472021809630516327,2317670402747001198388252251240,308312981777792936201655403,30831778316589461103425851427263610,162185370066125326029605977209815700635,2387034944959824541282809681056,232141208373131048906036402,155537688445777277531608459808732091572,696981374102832883205835612903788915725496,302267467019820483630142663,302267467019816075650634953,3723878398533872701730917553354,27156778182317086840015,156867889997223168684656616128699700437,155536227854754387459920287258294359254,2129510768264001333967905723607,308312391481982578569745627,2337456890013122228009368130781,2436525944407211570107343934686,291386249379627078609573088,264782796933714012697236706,308303831273901288814613731,34978161647371867460837,2416739461273719729718365951206,167503012097160015910174668602534073575,295012731564508993519981807,2436488466673677744489534297330,411048357058066173695497486,166173297343346817027320409715485775135,160190797717480926928280161294508758307,308312391481967185406956961,6302334118695569880105729503672540118806348703234383582626,297428516934256593191146916,101211870629,3763492480676610673863373526438,10304702164988673919436088834692520,3763492480381300674281539540395,2218658173474874540779586459053,15578673405128584822055051307128240,1901697160333869913147228951987,163513705180270131314024230653755332020,3921925832277013384419533460918,32173968282603196487095,34535493832798366832056,36306615475246240863674,27585225980556892053241344731944379,299847992103104139846981052,3109858921414632362678089487806,2307797108824925572868450817472,4107742508908418497,2218658173031756291474678879682,17363723556929452935472018985326019,166172485690398457189837095243128575428,2238416850724183394544560215493,696982703249649489134464017534816590239174,28337495925805704811976,2238421686427551918456736683465,291386101481450518387627467,291386101679666081696847309,2297896001934901052658784933326,297430878405763593101481423,295012731672674566862411216,32911838036754411623889,265995560126495510560413138,1388516896887678726222996641882120607733206,1312271051200812583571164243902809201710551,1350403942564537833399225782042702287705560,164178806342241250217923298087833441754,144902403888464179111295630985744356827,15578742729772703643040896451089886,1350403944430539332438731522341208832808417,36455018197933184128483,285340734711792596531975652,1285060426603059688528929517060357298853349,298634195694498312483771879,34831632655242214118889,2436495720228595419067758450154,1372184672503439754331684607323863545419249,286547741313379242513241593,11240887867063642683024573263847597223783634427,34978918342278345528829,696981374102832883206426034821534257518078,3109856503562993133419739551231]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8454604504632969458947804054362389794025166184342862131573686539832011609870676094242753644548714071823553655040866591538071770395881103033583089666079418571008974824335123638633419256288352122884096456486125441807219758273086255852721063060603257060728415310687460471433327424214455147018006308767980149933141119538349569582015744625629717837687552598473088834147847644965959990958105679134712571499675669268841358892236431842042160937054567258861170435087131653848408447730049532368882344912798265801351490156460018978369532706600251374099411921608153318822399251744327350658918036157524258554721224527844757977062838865347486764448337573280996167879178733682080836231031720463171080194080705384665358108618686225509058440370503855607004455518285230631013379265257936099202848023931821362857773545001330961643177871849737897801684596041182833962353819950428940590369627050160946997220469513583320724527658780831293564856424149031973629842152433716039837695056842112291545251236814441363785027166875370888984746092899241289721169648896106307213751705523751917497409643935099144891157694101498505234729379468132740659920928698609212440198700676150927349408259168823225059452366836585462214149088298943228964516557017814752699269235788907522372078977009430059074612645207319105273158175491678910916354672499686801336290920523325026248001546332174367712855673205298257887193915352110334249104683553300211576356923377818313093319334230993803299426914227989312470252591976195496226388042817411426154079947032937909364519875890192469389906229193600000014207261852633853234461079017159620999565791554953271488392876206000298509905579870850124349595155132285889308602693047239180981504860128640038004493308475511916529787394052677434374203998277693291336259524273279322239007082098850823921262471939724152091390944375714434746166751039735434569700396078443706045191938919637678914937606140573077905375548883935381662480306521481903014463282032337024276037980469964384488445876311577689607493337140163164402099548386791911144560079647623154298660941505188014452877177224224553662123823565269742212429456690258452377865940665152902947534354801490211063316444495017615180506999986752719901908947876962423669339360687992786806148581759781046639440524208031755209676434844853206390108284371405117880813923670305213264750481325034886679574940845854610272863072950316299107533861385803747038466613546220097874884358193055633632960662772769831182247918386683499543746743367406450871432522104486369298520157313956053286806076659798516874688340197656428022186436583184107429274666523890447015249671123898372176494897984567656568494717676383946632201341725282098689501600311558739278764294508547738424463924959413166818027834228913045853932749907028042627980567628051859000769903140845732469352745796045926338191048007430298513987041831709258751558236835990137383037901482409044434614448944495615364464457358010992305128292633918650124157849161896137787780854138488356781268291736525847871487364131477487167042258291831459204058394531230802319613404123832832874164238171907577654223580734657072788115147693387543153766327075600296805967220500498147012944314804400598044456648837225710561869482035142982128426964455409519831746350820294327758747797838443841483967913)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [28042438110221288936962,3549179592655148548,1361289658887129440048280389664088835233292,85080734004727865674330674356862457357,37192905966481298560528,326702976312435425697340432300685251581459,259947093583189105867265557,2297859734160186512993977931286,1361285005047542413680798311528592954103319,1361292982525234388692270779564035243087391,229723062631075845329589793,36602375944750834128420,34093618750726335108646,1901693530899485447494716495399,20852842772501821809555395412170280,4143813095423579691,301057360770741099560048174,2218658173032098639815028774447,37634727000958949561907,3423140386208716341,257529537037775644066321977,2466267943767591090154230519355,31288920883831541241409,20365421138231644363140675460994627,6302334118695569880105729503722057720377763914230348551748,270827720638989863851169350,34241282748907394602568,696982703330798934589699265315005591983689,24339485792427016597706669793252939,34535439789602838320716,11017880384501792232010984428409644335335741008,36749337333015270102615,696981374102783336583550101968689448752728,1901671769201714720458137409117,2387032521352242679496432883296,297423351251352848142472801,1355848464654430051048671358871071753246307,11151712112846314364934975364545932863846323814,36306507388855183971948,2476167837747515523384649160301,23041778062448813709110373809428078,1546370692859918862853756888927043240728177,297423794045288006176937586,2476149696628070683185024570996,34979170576848733148789,166173459780896683008791194393155671670,2466258269556732706572237543033,165508034338026164024539543124255446654,302267762492004611255801471,301057360662648111432373888,2079970197102013431823213237890,285334093019179959473772163,256318840042486368486102660,34535601934582855079558,295005647204103770776639111,2387036154918913922263687665292,36749301299813494134414,257528356446190115056555663,3367337155682124784364033808019,2505882025615091126907235735189,19959713518990767974763075358463639,4169522301286625155102569797272,1328614575402279006254626475759527662720665,2387025270896468041701338912412,2476109802076023411421133739678,33060384707474399073952,223678285904736399758464675,243021246520722781740603045,4090301392622498481252409874088,10385831803404314033131170755810998,253908023169185270478725872963636598456,411053226980487224038823611,23123185018779166221138430469641923,85080734133492976262689068722957358796,460614315662265969858451149,33797822254624552359631,276871759909884328860096208,273244834714931881091110609,20284826335851861729320266833139410,37634654943364911503059,37192960029470452225755,11062509097488693951017125307846814380531062496,33945143977044304172769,34535439789602838386402,304685908918776304995669733,307104351286161486278301418,680645826161727554313344410589044968658668,232140766624200333775738605,4594082886394812142,3927605124642084591,37635645810052944598770,2525689065948707464516047214324,2387032527107716926675613652727,36750039923142027220731,1901671767873459075158502283004,47815762257045511870205,37634745028553745962750,19960278086147424687383575307228927,459410703171512495842432768,295004614078322860752017153,20041358196074371364461795717682946,291385954105702490733385477,259946208121428378947196681,279289021235282238562309898,264782796915679820830971659,1881896165367509754192568358668,2436495720228649453464509323021,1881896165367509749794790807310,3525804362518949643505245525777,162181394238419629127263435800323299090,3367348035571725408464978876179,23041778053986333224013949181925141,1312287004208619690571254432823024769505046,1388520223446579370912817322053839097960223,1263270388984785606976159265425265105311520,19960169089388443691848181800867617,85080896432395979681468193672747456290,166172810535768285987940306368754325283,85080734083947566003203784101304637220,85080734143412215417198796830121137957,169496691514600756586147933799960254246,85080734083962073113039159651401111335,166173297363152648434486575964558792489,70456386216586847059251190246918002474,249922448552422045979533735536020297515,305890702577699229794441004,11107099728096437515142092565397331026569598775,226095842306254599969642296,2505822781313395774426030544697,17038640560222510199717403774598069585535932221,2268180609716298340578940163902,16552347919230330174861205494044479,274453169950472785764128578,144236816255699510408233278015553935175,308311653576219420471170889,1399410589795486789484453142734697555498828,285340734711847580704872269,23041778062448813961316353404704590,276871169560024181851690831,165508034357877941549763662685065451344,295005647258153567937763153,37634727007558166058834,307095495515865831752832853,163512407106055497606972960848680130390,308312981777786339131889495,291385954105731089848112986,1372180684819442497272825114518492808091483,165507790582669788243555286333932967773,297422760703314519340652383,2466199027616472814692344633184,165508845664166816709109368794273290082,279289021235262444668557156,299847992103141523242325861,276871759909884336914470758,301050276284162521898817383,2218658173031756284877609113448,2525699947904559663630645041002,227305210955813391914637163,3763488853161210035821708482413,276871169560024183193868142,302259202175839142352951151,253902021709162212166834032,301050571432061099081242481,301049538324314381729175410,3723878398533872686337485444980,8564063334952213800136677870360157295491618681,33183923690242615170442493933328252,3783299521305122741461758973822,1339494970269310793653317756845070382798722,3783299521305104727055732283268,2436495720228649482054496196485,284124281611710407660214151,1045415228786829455761797949068030960080776,3852701525458814919160260335497,3971543769230211425550576261002,3922026173857911161597739407243,3971543775429326372593704376204,4050771931744475763144120211341,3931929687973079256753804285838,32129238419872409224308235301197711,1045417887567339584087673761923824240170896,1045417888541014099398050326985730058033041,8564166793420803048093654938728425091928102803,165508845783010271029999256279255357333,8564177683784798918624673400602329491743905687,56377825827973983311768,3723877189607782855722345994137,295005647258153567938287514,227304768017763045266855837,1388479678179248478311899987806571508799390,308312980876996044913448863,5082265909347024365172429729487232281520630113186123781334235967854509,5709682301696517112872505862614483629014390703,297423351251339651318585264,11330090846528293830519147172176117447820056497,32765309057824266590131,2416686261453242200233012402102,19878583880573357099700322149078972,664292329748109851069134687919590429300669,2466271563903627561578576091074,2466271563903627561579649996739,2386991416988733892787251746757,411052931922660649335396294,664292329748109851069134687923989281118151,4040782583748739252703300097995,84044908667263852819730422567269238912854515521485,2505822780280125640801743280079,1822468996195931855299094812624,1312271049821390833731057080786521673439186,20203181662396659634396659433084897,307607415238895803786696540796118208073830897204123077579794092416649469827046,27156904261108635736040,1017742977359174497359061725482584700300035361186453484,20690444833085301362648715664300013,19148892559434359068941996992370670,10385831803401509659648809564411891,3763492480381300654490329716724,1328619227943653189255740617620301629364213,2416677798529620899475105617911,31436566948994058131450,301057360662522765765613563,165508034338052763786771932746946189309,3209137970885015514880561168995594589643259106754063926962163778938569005738432511]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 33434413576617825940387205140343012908461680923158296626594288719906658102122819128063237149171267375468527635212035856815343383201616175601674633219144410532363693233424347910678776158083321451856919472863573563875123158248856280352797644748313173083629578600921442209222534498285545096523270059737389355167334708001461247971157698259794490707185917340401778867458460569210259711537143680501881693864289626498133193372523938768199735928727663470285557040613334129782345920707715069407084741517686222097443383866429528692589347251782470889777221013889165294674932785874698232585917936210142062782540119873339322610060957450898189087513350060185358576848649627212306710384609458137173109628011205701015193419719737075716989952073144677585699528527826012018067072078370686924266621027754350000039804615732678820463754938112870783576209395970334295250094351621075086585027267706699634582587960026881391775582291362160228051687384945138667613710629351711017432722820420754358630607962663008689906910322443188284760313010494549656210420305737787409780826039192238833972501538345481308968849601985457800999986179019662394297594132890526996092132546231561002187209384803332992542667939487966351536989649615963451598329310926835363552308278383555904404117080653938919434748986040418528856949480805054767157015754882753719872674358700681565040381701052095783495541638871560194463725338540014040280318464535176344065725423311208500917145092944831513130815472660298328728615707496438735093629153448266756886180706000764268091425827232845751110907043346885279892550071750482576832165991772705964150239559901882501908454600052623022408579886397631743671905542706610734753100174267654349385147264898956371166394214905217017875470190028253595805245425812626502603795392423818754532312080140421454373966767948331586856235445731310787118926354487907331215785904195147789179433711015974443609215413440785803555720414610876221718859829025091080383848895851868576957039347356671144032854188987227326434839501203312227743400565834014919034218275193326972490981356528430963747681840775099641092284380197273657048089604408473101077519330401783197689336920496353278228553459386198600838823895431761896816036392619640670681717367444896150299749296148677380509383081709052798358218689423417193648538017228993375226695376403107722513964180873624075886527154212265274828378589906403584160488513236958427527731268739682083592355385331220302845647299802226353793802150077102194094608182665209188200015082990986086872945816551411751687407893988701382656133744501531707645133330545179422185651269520277237594377885779296454866294276588208047118227020232643765087991077027310380365006212438408261004650499806098396331668734802685520556557705792641614287929734503313452532549459012168287863316809187125330334906334624937820768590593550035751213720612184063316514697415535746368099577797794449589126474635542591566032992053464054567987340049543195941850552199413794028635559316291992988387429840480525435215849065997790521064444004025958287885679758637281361984875930366851660354924498146622024864288748302785602167218782823648852159847505851861931698670290896569345715070375497520152406302091111843077902037908535709776109562053438515305942575786976674364728283392847683000576672882937595115616124752022082196072893736854014255917489356520441952307528173223052433778848657065372366818713145833064512896329242660858499936171546610964609186937660586508050103620223582887963103468877315438676599737093691557832606820143497922870153125629949380097602656055727142670912102429874409669577267654254064002802823977948411947219643676806263162955357487034206043379801721845834150870206525915369799474602530965327634102981950623646367388453580263807082798109241004194140160028607159898106289084303323097698292094021652578146044287446446089519154905374394527351747908103850530002070098893222385674224082)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [17282514680680630446739420717520910,37635645818847963879444,156867484309427894726150206678531840021,3931929687973529689284308768795,2297839181240535331790813042723,4169533181028651826599611373609,1045473723094946712553538922791255473657898,2297859734160186512993977276459,36749301304219057395762,20203617472903584475651799695497273,297422908529473087269967930,31436548934595548846140,11330134404665263943788421590951755851180808257,85080734143368687593267697174912047214,89893100700505956235102878732905139253092898838642,259945322245334287285590133,30992789678531565876379096182626422,6228816243121226863909629223116287410403103902066188359807,1901675397012191247867096078464,2436525943521749829172438472833,2436498138227898598116036319363,160191122354913103394714178018261080199,3783299521305122723869572929673,257528356446190115055900811,257528208872217734170646668,302259054529800367040469133,297423793973223808626890894,297422760919513692418054288,1350403942564537838235371818403174439131282,9220546852599622759398538420189704391836503472924705724568,2387036154918914045417848608921,132938378281615741807996790266658822298,459410260377588336681720008,70157743585565072092316395629452538859636633245897,2109697680940103650995024861386,31436512846421143689419,18986237071668530625734875648366796,31731696813386354170063,37340155633507915405520,27747164064665387047121,36750166096499361028306,34831578539479455078611,301049538270257989645080788,461828407164722774384023765,221258367852090647583955158,295004613916182279050860759,20203617472906831516939932925958360,160191284693422927726531352298708736217,154207811155368126830118547035684608218,152878502029946001881809438293377423579,10385831759876785952599403114961117,10142413177599551355144972179085534,1355841817540865734381935587041538048268511,20203696703488673520364641367890144,1372160081785507831076795105509058462750946,143574068497001461475301993630702508259,84415795567515961472821514555293178084,620393787762087935201043542103521454606099839816690817199146997990,2466261898843615327814699456744,165506167989909960657036322374332455146,76535132486480087768138101394627276574863436143806323259283693,295005499630151183516178670,1372184677047283867656652486919145144260847,10750004659414530742772284650541872218858592497,2545513032424336043826134096114,1017742977582198282897980161944188125007675701120407795,20852783340498275064686309718923509,88064038137256063600734378833785194520983415822638,4468072241212070192,301058835699517911549024567,2476177510334555939558418127184,264781763735840319162915155,270827720116710870238632284,155536227854777360888154419647360276839,276871759891869938404858294,93911471977828523793493732131549055544485085092279,3109852884902137712962876283320,1285060426521840917223159052494453521684926,286547594045691218167339455,20852783346543937684947298684770752,276871759909884330202274241,307104351340303661748001218,1355812570954798775365231391833049047636423,20447016290455841378974566117939657,295005647204103772118817226,295005056854223827994548684,3525804362518949643507661445581,2971186666981141018193452112334,259947093583189105867463119,3464748115433646903008578488236574199382201469101204135132644789623256,6228762358285271203920420366513895917538060514447413221850,166173459780896683451999504693614680539,422944692671216285069097370822857000973370194710216559823384648159,1372170715609474109194852408246926137137635,232139142337794793436715492,15603927249924576855393080819373892527286638475972571466455269939451581622761844283885,92816416294496213311373881950473363116320399202804,575683305181818195594616535578184731565401852530802251483556968395580049176066233513250928789755385518591]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 20132129785050828679902273836229389751444489997251934785971272028473251317984198656344023426824883622108969715301058151669022108376905707534270769620154208851921750301837279298593867909760057652569030483179458477450661733952878822038661032693877349343111811374639103935468191090332987709922184178060824049137179664805020515802988258726716014325764352199593417361560769536520248990367147556923281909169355794200780457382544989094097082954882672464001004119256911749791352549015849872319020356868239504470984015175781394163727151081162209774520727568206278588716615376851287634098047202287510034954769537101717973247028679115823278619109374689166148526297945397726676189836454284387080393045952768772105916464936012071562824703844932264169010941367136596287680398670536856868875211404478788243232023251316350271993330040344340443822568319198357047601105018792909369957269427576380801401619730838962916362198059373728833852417841551970581720648890402535948312123584403828059272713490588489385815518381758596771946180617578923750627583347670108098828273976253218659358732460334057563884321835662352085587435296916889922572510983901510002004003971869524538226166602267814043862374118035546076847990202700885086754337629128468327675866186582738630413543043853163760164219607296290217857492895241534856211681193012080701143214053706418507922633446904581533101515582412785693709476544046056380986373620799115776418914909466410371133241878840841175562085834538436757627411477299644405808558239949783234943620822351433108347217904907526516256127047699582186937340253740542931726685514191366394617229223029804336473685783068758574221803598484882949959656098998495891507793710751321864839685792551214942273318611840327061939212803940763027076037246766035586387827364744801778246405802011543559802856953452937642707311233878878790424222613194492614522764507664250200014300395486556610925186431102521721988354593890219615277143123440549631669898449379865474658175544584704008334288746088654211444205324004317045242558749532031288166703882856723431073557588259956297725230190723214972399186939401835985123175759432307486849203122005579267366820534546441199672712687713705477070098886942215032504840570887737544510115636653885615593269708609344717348872183349930419122232861693062237979143452286244206044606013334437699770136069923679575179006187663095993662327433268239699306063641635020336475307613983144705756439875738107351551319168368261744611322173247977080051233137224276375025246485509320397250101816496409726769614235272174934473575660199853608276772511342192009526462814328544037714843813070739695422242285997509420050792901054500183604834164973423431934447650300678484286817722677692743881397922638071449352945944468508644480381098921981358887052758248030119048184273672332673610550228107314349785713598595866569880803098707551629085355544656440291318788572792013332346630887350889690872747955447658790486827138635556061926850412535132299023869264860268844234215958053414799474284518409282176354777327289911303490443274902394903169940887070058531346849962272100372374577728449227252437202456377001459643538087519253121448211146859183906879850888500936489844317663726771568949673623793668701601269164168679902192213386244378314837572159762391139474772723705142561887491930508556621654888008284645124133111068)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [222469359995307095705197218,760343313363892000081722630224128610141525158578363132,2416686261896018120989047167776,9456561437234166739961957910795121734154361649,162184396292547006478831984024659958651,696982703573979861394791169946106867522430,6302331123711912283043604813698526169277734638658853444482,92815345869615722666225908219444941773761346018180,20203617472903584691835576925559685,273244834823031467629714333,137396319766231857243824705307110675236265627622340,1312271049821400737251371363850716199263175,6302292200999905342353090678924551038734197439599832112072,16227829380080046607421483184561097,3464762925577558910365654439864478503405118495517538965545136568572878,3464771154908150816187229274695098644041451337034345501450095251332049,257528946796050267701943251,8563976214690183759764965606263517004880288725,3464771154908248916855760468701216138859368775526440892958828175203289,93181702675096647754299024281308478741186595232734,1372184007889431958353581446328524059352052,232516635369977510134318599311938946701070642397469644231590822096956535249919]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1848531593155123746786097910398730265375238630738222333875717544801821879211012287838230257778307507788649208581211203942482710893137712183046895828833269777538875048532813615195055444576706693325086714164324926775353539484217382736441500225359789052522631817664850065572716828175800465591258139822116839058006225865447521042702267462118670302467558529343219395273111342251099473260700754514413334176838737992526335145405491063590824340946056548149545623769533102663901702410172842867816009277353732801820452325476703289855852704100785666608650979379044660700957386512440067116185595995718272862375245107346720133392154413352744520105516188279255001323437662176199656150522477735937657803864226586333505335268536695312352087591811032450716193798993292928049557084344682168516391664873831913559119745898698724701561827885426667524356602748065742172103957278245805459333358683014584278604550157806841791100483498746285645815386620521276862300428841277617271803486159551562300633036404225126039332293800190432914301672476937945869746320120587429038070079285002202156751705746765365647799990184508965946953756458983158870074724886320498030176453125142239603728427765619812422785930540195068243469397683289604558790774912596419187541332711146019205653883257890415761970429800478964647510209196032343208008200696825113239967611471516147055812143525315235238231391151205026076608665030072583074775284009060965444066896095850131517069794017799327125489179765172555013041232941003595807924990496237711188920430180462629499995021296378014915349301067418468025332841976370077285956235854279479095172268039028182094590822267803900223570963687879965920760265261025316941761990746455311282603680335033752447013729483437638721297184564647097197293051237539630799301697270602218276343328418626916348577819400417526153211374477090844573367792350472574858205122219699984408356454256759568122013066617094321168087190200520201319139136756748335819379120731450861259294388049411640264840604050681176086164838168458384726541962545093918185161127480335720532447763923656480880651526492154801120085035305082886304036352114000043362087160448949473349686104487874644824640981680408727297403468813133560901400221792594852157844069221329440334245813364439793145381554655944872537621098400188900839285681934653673506658701759819894516224714962898835846207503878077743141767951032263364511417454452722995691145837581074402645976493512523122888421074587389041818495801933586485181549722303377659606424787393116244279211014301922076251521740989256730069326159653694688308588164498397848131102153550215361405748457015327479750666564267711095700982163451328598994389155337713035181879208278604007817065654203299112661213142190640953984894318358222719808606019713075825621018472543731050449258940665251719373914234042682451879370149487370460639434509163323134607429503363344104075416382504131165793904208326115905706707150689)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [301050276302181319259102307,257528356446190116398079077,2545513033014703918377827081328,232140471296223759107628312,256321348637542010306764070,301049538378357579942173992,769322778442371257611460987202865189964475236841594154,2416739461273719729719708130603,167502525002367305317672434099403529518,305894243776030252389768496,20527700220892117985382012614090034,19797929612346304102956218670292277,25556796853301620841679832968895798,2080014525801965701908995551081076813110584,23041778061239888141703923252993338,3109852876342722333381017640258,92815345869615722666225907009190956585825083596106,51628377710591225010587758362088213539253949302529460232166795,37634672962157171809677,89161903866935869387191890123617354883733221318040,1045469069985546237749514874244417537744285,10750227885976458874191650348827372775607901600,89160164359808392960390549098451422396775747329444,19063861473054696994738624128004625456979996503386202866123523456132838707734352371127,493689936186206234936309739038700952417433082229502859931340185017,10750004655426765576253057929986111915490811323,8444769050463868614934122770168562021311185546049032970076125205861898550648259517413180249939405,13600105256195083090654523400302770923558048288581643231105859949957242004446657813970,130194539588971629050174970334379721748376814192583132519406974620725028574737916907154562967772440548934340376562239447488047910797382390133323364268798666562471581100562553445869,28862212576882977916907004919763572912864278482836282213339266973317057994847413932806185175401211180952951332351]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 91181496182130410569657242933754633597717330146208220284876510832334048229102802837222534632199302799043143522343052524031069233236818177675361424698741963557750318137642379635217930105327351965457546204301717599906542589302871166601033941169707279693561015952442890690348381816674933185922454728968930348096864897554127407288192441945001088980124072540167731716127685795829821284319779879970197697454725010933493089823860162283514516413239737813630251012702171108607650699757344536942855960195619625799885227450605815828416120802150180598763447881301264645861472979426860574141384021611255359116693611146194920054349223829968308967718854485579516164577955031751890301943918150739729567044243518040783259247549863246841553421348930935852100578228378194332940568454182882726209786480250140147562785704110716062339447624217373202769096202602066945256853898615710632801655451986918360170084271994938161906553514880508981038556065292390332840272079665075951881464531958916925198345504623169759258612793197936271612991415129005427688939864208290507535915398636845778158594665303225912821430925873208052797112953299700184788370092437263876204938453329202999506412943044953542762095126464624609439741091761886694122547223345995449200386439356290266502733817820561080293041950593493894252584087532980601003213759201018513475400768537171635432957796194841745360864399390280771683931683119589952481168022666489105517163435264708362481001478752274066959390681947752232771372284762466401595479121675241050159408952789147925648347462232767246547841180079074942632243697841506232151879740088595867759893903781337016267864076872143699111469921903777873604111653764739971943008209514136942935124116321831867932986334962361726882220467585292789626455513223008725015960655928893679491397132509870711750556810457682507965073032241647867148554602795747758125158325919651054026327669038420864014807776221182738711393404787268297445636630666645705680809857804522510478043308496314910296981874968844985387178539744875489285873812679213907033868695084994462269148208115504364716426968994458261836070864820513050014138949492936001314544063190274349291951640161689289501423347390698590899845915408993272469059018512936193937762124474791473129578313403668907128143678223346362631451751733282135475185558576897428106066914873324385078321905404928018843608091681406500710009071793640450379434926102837115859717974360203546098243299572597509384086331625491153427569870718629440838564015081997457162883551066601558977130869585422574800320596240491055713415032458333163973304489816178150984053630400258777762822497976923463930089533044675436656882082408651639079053620751398836937941454370865708646554079875240402760431944610984965254627637795968874806225772154973908500788746082992760746234009136938139490419173358964330542134407333256674957012103715449614670200491204983330210647435847628628429043017194905982993100)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2387028896198043255503705382550,93911471977828522657649030566292923808063712829228,307100218206544119268908845,20690494353107233696700559842615087,305893801810840989211926320,1388479678179248474685122528962683984682804,27451890065298370502453,307100218206544118195167031,25475964284228668315058909844971320,37339579102378276298554,2505822780870565797273079390017,19797929608717460338546900405559109,11374741344233143026665970424520516869722545993,301049243176385011509763915,6302385010010440304741216033553454000556257340604761448271,20852803126980523401078909984087890,1350403942564537838235371818387785034735443,297423793973223811311673173,297423793991242609478180694,2525699947904433569438148829015,31583672463447324008280,1361292982525184873510027553890273642749788,2525629820908836084483007717213,31731822944967077961567,379619974628471217819819872,419654286280940115933173631731898747582434223721605469794109235050,169492148205331934383650076477307756399,1328622551013761495000039131164962568806257,304677644092602646525288306,85080734143383199721626390246577938292,696981374102832860234769138515367879942006,93180944319081497982880971539567451175019683520382,19229834001948184766542715505778561,85080734143412216007620714575462932354,2387034944959824541289252134791,1399410588902951807642237178504277382930312,763344508180630834655385001966662034679285515376664470,232516966545944268058933082320516794111529474195044115301202802537796480180213,1904778989944388932141645384304322482683054717938627488287468724554014779119673335,93181479624093173159436002139536754837605115437051,404842535946049478606415597233076077091275004119032492795193597951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 444219274985862335389348198062360724915595496588085623456564740941312711084584620420248483818950222617597460278348936880755721996938648033880256904843261256824192543504901878782422629854132715876942054233492306637411954236891752142727981269133539377706219179907433459271134980893836328689804839725176929337424624414833719299163272565441297591505634271865690571822977376226773613936851876850510547714032017525373800085641206867734697855446730886958041045893392063702554330117194658388312113980763696291771299852060214983762307414248054544591648841397332686209790906948110799122193685288636742836860917436060626517864660319833924902126801855877491071864416289584944446259354742812255907052557787022612441615280841514866682075802599251760708848325674664869655496262150755764013629385752687308869075648408796047690745548166637129277289569857469127210507333764209562738301280320665925471066909445777462238039381478189460929257698639486113446097020216474715895312154174727940466876389490576793511297537670957571488616501517140633960053173135688651161801122350959741550507373843435761516839373648386651727200046068431268717621016095997548752984864305639320020600697706581409648327700336612837049854415275200000018940785038717217272857180152213777780648316928280422485416483400585977452338991816140515077014920270501981481516381334805560042673668862290282714017835744431487893017363753799439373218310682675272574242276161586021210610175336276200074726715008432613609982369363689514311085982901806718379118193886181907296080115055709743580325853195953830046104251080128194563085793913074628178112001867008915838829202258748962437113846866224139479681053404015040635325592362375221439557720345831338738573952007397207745390202416831542412833099388836389049310849152001468900340156802950262882784605275020391789601416439882630271198491695386041802061587017123520697740328583455378029182488869989061124379322907306701259697158223165949710325417512621692566688278781337515907453862379459526415052874033628910844994711825440056035734807221435421236794917759585191582974019708545754885864974325757709402354322806155233217923473790114851497651876815313684037822814449960287135313699033790982558573119656303882728554370723817014005864291448635251191936808701424497963781211302843684818231818361802709189298162097453348675729392663920575421838291395146972480385029182813169528006353731602075519345685107788635834318127463660961754615806924391227217522963421189536809654369575037204840021366280753074955366507817432405153860411058061674693309850265890932275597730879901371785663290406108879899420574276012453606710501075901773101272129209627480917114026095086067377778319370671754443183931103798208606506697134990412333586187484323535311092437027788535033410463127640113526224940638272202315640298469394252514597665886276821400080164901215985693330951438183322217504224590541461427369828144936757)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51629137975060916522983240666920293273885660775408946471936198,326702977367150439275833100081758615118074,33945342142024709742895,51629137975060916523108467901341944328875834410257424527040878,31140950614475461435759,163512407106055497607063043837954630001,10973240797101630572086985925557503430237102450,422945898291699028156278707543412259582950036392167084283313168820,419653884963414518991961258333149895473298846976598928682599326136,93912854950745110769308796068974814712028066750906,422945898291699028156278707543412259444299543066384878865436549630,34535710009978527064575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2122716304294703323515355551763103931505187016601023573444237569962960421155819519770668166407230411345016471526202881957507243130429865010493105049654110162875602086657527242625801811908060341228343323462735069694659965816767449187796377407490663222942660273174693058736851108927968515746439265305655116395469551156971414907599931833035982918705825753270526910420163289844750872546169903419969564130564054535249217946747189441456697341457111480779268201578778527754772226223135521640870019419683302267950043987240440416478060315569663196047098050986391988350278248945501623899424356632372279225331710907634166945990798064848728998392208527037576489495074658335448091328743533507194932197994951891614306079451877547387068713067269270736109832278950092617927907688503962137810324170045312317354939483463581077027954815950528723705299005735598789512520446161347025365115969929579996217695580375726212612230217856548333436168844746759489721432327025054701749711837135664966486561661333508478832228105419711710366549250437263715762591379925778335221731142135495066009706592756572697560236772416170079231066859302353214611812746173825701991722869171762459773757128745946987742690840697930890878181647810839747767158737793212687224432510300363204699337013220924948663625685506365235498025180757424409127966358012618010140762894207302317324692657518336732383893478885369689698412710460199385353823134694708199863878583819071609274130989509487980619286817841614591723582103986037166188692272225498164433823980027908406000567496108094366289669150257130725438501044217509834349440384908426845537061513913682268928237372038507820371022820122477820078004801453052460331087480875867067308917210725824514029210560009936342170017282923439522871533108120921510310816865493773763342606406292973499484451472026757336446954430872753027381365892789319028366768605749854197894683845362764592062812051869240486677022613055982128224817305383511156022969477472562368990022588643058909031680435350505081717261459553289001280942727767390909109985694270427925434380842975955076513992495988610475798543203675155216755292493151688525921927000737164539848365774440403088029444701535551236104462081953445354846650078394538528933962929389109342542797966148475007449835605409310842677133975152384204029958710927928889950081250365367415448735739425307661007385540813608706485102535306607206688427891267499507127546440662242651028652757218572069842044570300142901278249690431041954557052049472090131624834649533387618622093609097949206428866703882047512845605043374614169856815007578130613774759913516155033472393271343139188955783355311924125903428383264050919136468750449394131461829934373531154431362446402793789487737880577075263016922186639930214164076713262313766769916380723314602945527324229093372074167642159201906961391179957463035653649993048)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [299844891680778949317239343,6302385006721303286496977620473664979263293224769920344641,6302385006721080104817097056134512218209517097689270887271,422945898291725966554457990746001157670553080947837778990048650138,6302385006721704699910551171690212622192200895277027992497,6302385006721080273600474443507234206666573022246569157554,301050276248127125394170803,30830530399284500837738257286865847,4103816290599479792122311665905450514641462203,2822643538544131416004001145789,315962589128784830516278162759269346825531237344216979480529544149,257527913670269359289574358,27585225986601521151314490605478871,92816461081100220736602829895634927973297193427929,696981373615817339209939120385329359102940,226096285172231957805474781,85080734143383199721572292067951682526,379621450331966111025308642,20527700220891970375387434463536099,226096285136198762739934180,2525623776427347999349089084390,3109858921119466405711731139559,696981374102832860234769138482382531109864,37634745028553745441769,257528208872237526721668074,126291913823769722112944677404126487535,3109858920971676286937010709489,93911471977828522657649030566292833718478979376114,277154422952923298767151708064971564021,232141652212138812049335286,232140471296223737095267319,232140471224095774313161720,304677644146900954252747769,304677644146914148392281082,30107896884559181423611,34535439787401395217404,19148496354543554003092665999434749,232140471224161745010828286,232138700336730668893873151]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 469823044950484793132338776795207104203671893558657514233673232980385770723510899715800392165277295205933634473961554580828246859476316050228041344179134904643068114482417094566648092667088156269055216990255789112983081274866808946310773080561579981422496808738079117314931113255257623254221063583982281466029047863271735850039927923849536738338667818817903540694280612212765459341636836427923909682776268190310693382591739860833014333839685253118480869987228788240380890157443461575855725953369960796338817035766743524144442896112828743082622275094731454755688900268096549768258911784462460119086867870762227515799837650285240071286576767044375644273406592890014767326982860843976246570848883622015826646115029799292522205195638981292547996220753714595752030805159972455584103148760517037682230009077617267561442118162348816077296724356510055462018825832609652897683176927021510418127075432083072655739306419130879003770031328716765874082348190775508550423819483488363534098423359661415965431176732477492920679971888781329540042585428751600757714655377313850010828111959579218942982982267155517946827158584055527269364010863874439205129318194450394899580576118078421345879819045190937194167236912077308119341029698929382158621294960284509985909278708792521965167903826837808606036493212946994113153231857129561356269347633015463312943592154577654704344261808350667451754389953498734373538611319534910756525972541948906324971012857533205795592017063320857361427797187456355483496863475766345534890233385061853233258354113231978412813902675690480232172598391007500011604773041225472520461104216641506904612296394603947877468164083123556763877151946418318704789766883647947799949025051199619197157981493696584519594429557104602538473424225259186739537850962085149960346513376789445164965094088305124111047912016708682961980905635541942469876983679293308909813273081004429802784999755992357184107365155583395198870006446544965307770986248845481813384914154322905356076434468320297059568082145807176779791698337881256376394964005484863049415793276242158462367542745439519600497522991872104745393752958936685009494113008666246126497673538171259480673952903364678481459088019891614977393207129948088532714226732937418369242920513025610476040723342589820429565407411480786717633318753439579573065334884535745486590078908040591530134449611134745777450883339212031606148468534545413609867627027958334300055387214251921173281254551200563728750907664477147972643343153333093828228141612318680889444120152983580500733225093621228424244350867780387194802770266045947978113916956322013253829766234705155147191068991717671578425879450022453486087955181988047290928590065846945509304507633188647548981621860840037869189227127862920947038273171531321144593146009955319858515925622462190813670767638153573726117988082137047444109057061024099893179136365986588282803350517512660823737489813380005562920685886212875449804522594)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [291386101679608872731812864,291379459914943037265290241,284125905177403645358384130,305886569966517757754614787,232141651923820474967401476,232141651923873251525534725,232141356775963674126197766,2505822780278162044973783196679,232138700336664698196206600,2466208699613433628452416005130,19148496367843361548555433010406412,484807589017359793157973006,494478995574276826555622415,1372160081785507831076795105491464125588501,18580588900150483408262286074586134,20284311306857666481753824161047575,4050771934844069234673156006937,479971885738956260898907163,27451890063097732703266,15578742756372318553752058379772963,152878502029946006309082059179198260262,295009336624980509334479922,15577900838654786720336648629003315,479971886423562783526233140,478762960676014545556218933,15577940457572337426774320805454902,127614488228418078286394785477276640311,15577940472081513693895267054527544,127616029879760787607634872989960807481,127614488228443470303939665923268060218,9244587835104583728328996034019015050939442744123271554108,127616192158830149749253019072460203070,4040868419843187223391062991935,34535439787402737394755,304677641894839427003229296,92816594765805311530956490062846807131882357663002,769322778442393051635708454416772993189733868782920987,748378731548155945006366071413098207939578939913446690,2515764992124387369759432254755,1045414564497419437977711196818509964846373,127614488228438632829233309186500207910,270827720638989863851304232,154206026224086379454813632982305613098,36749175161640532419884,37339579102378276824369,31436548934596890371378,20203181668442174266257310410482995,308303683645916501410686260,379611415068972046080714037,3763492480381408760679576806711,139216594991885518116872620912630229903284040934714,1339506933239945138193621799231560516805947,696981374102783355931824569079836967970108,11329998260472631148445881274816175637263263041,291380788206617160766235970,10304662521891426229021343541241157,301058541290275639657801034,3783299521305122719464814519636,4103816290599479792122311665905450514641626453,1045407252607419697117254348741388343616855,64474454428924465145944010310200108377,30505942512520507678364206554195291,2109681968446872131483138532704,36602375933722696131938,2416750341606096287780224247140,33945864616762796942695,270827720044578493034308978,276872350151616307126084980,36750364191117461693815,232140471296223759107630456,36454369591613561251194,2109681968446854117084629050747,19554144555080691660574682469377410,423142632894703492829914499,2387028900330870629520073467272,23041778044314926414897535674623369,6302382015757979307121614549002405919358363203477554767271,34536232493511633544616,232140471224124361615484331,19797533476369583633679352491681202,3464772801215882809618652954818329166262378779908720341067515273586106,160187552195214980568795924941798122941,1328622548011548888326149261186213621409220,160187552195221026231001738207953954246,10750004655426765576261520853733520061375718856,10884075913310527343707851960012788206877550026,18199346457978675579520060051581749399906166219,574732601542172836363573206123508304773011748571194829,696981374102783342633197795423546388784590,253228319048638126180440218127293556179,162185370066125327062785836501350491607,1901697160481371794948727514586,1355848463680844658961300106156012340258270,19959792747151953893161249061414368,301056475002685020172199393,1546383989033822052504971085845940027139555,138255939232536870584416698647663912421,19797533475160657814014123232863718,270832296386564773354939879,307103760558005563345085928,3367343201196612523255367607787,2416691098189592370070018860524,291386101679666081696851438,32470161148235592410608,19554580365589830831756183861208566,297423793991242603572078071,257529536695482281176868345,3138931044100571780498324508386809117894064870953719571967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 40164897141824098662589377691329510012016266100841520257469226249144426729701129360504630041838718618102905797502047176322826907935710465382816733892785081798273389158886857564567711317888848237054070055265467490422721886789122453489103213782357007812980676184236531870349722187757472741832757522296511161864883212025590035457194258077147797911744594258813953230618090786932216565277431739300199976376363616580323177634790862239015317830186760330168535920989123782137594327860090921329718129367914040313063272976477237186134683064479899127947508155587429101167794166816343993224589799664918236582729590463520709057863487674946833292525878443780259350980306306840679734498086330986065087943876997380067279225115503679660373456303541865442572594902436557301601265791483468102291838790379404752576986162077859586755800937242869235257343254205198432646517397081253614100139215346672819443054264534026910565133933583238323351468489177487375166267135286987885108935951739903635188374035293771094480884306064914315016282159412208864165933909358832198514939638491798398859701820720533776548893214227143982614371396461105552392541138887414865425383365938195580281418672993109013419175729712547595874109282552006098786781690976523087950187328868184333529723001691351578676947059866799997368573923009250752647446088452508238071628156696455976592041432823644997662205811331530880673927512406308105503858713681131391805951202308997932044700560755103813013416735558619057360832520092466881814487330891860747877877542991257090388809459520784127965398220745418528760920239055416649102937234312992950740317277411833163209969587863418893984501498673219658737631395718099297543853620938396021782416948610881608508760529408756711569205996383200830819139575898833799316929489311277061432656629359272971170228709247685448841126629809415747230195980646312429157874023211980768929928689520243617994240955655975363431495117009766664498156717273868747165348366038547300311179010117852638805310162520415870348137813559378326058135085169614772272026512222879928830464465709772128561807348797234126609900530426265341536843747196208868606324850038523301940734202082410869156837861556990723869584114821894391121527376990243187888383880315401946838207539458344520817917840620240046747323826883017644521369435010266724894099810100819205219697536655596510702224324395010513332954874003215311312314837825244764502391090676732871399101288219708051662898412319761385840121048323089482093557620500503114177077922350938467765915272885761228338803303303860069216159782048329083495154453686326668739321517303503047341381887549110104836458844302570915355885171637385757963431792806101531200385066260257295192281498807092248688242302017038194587854442310278620348096441008497215800079469070613807754975829301299336376411251916952802185021222196077191914274634211562381067908346118239303212129897048230720169960966395407238097767650449683050675265765331297740273068521667843431191641346936448561257272775159890424191087669507249111856846518878203494691466430560009723110716198328443789899429795915204156199994359780812165005829795345101749239486816074801742302868433139000201917949400533356009254742236852722241984164960693753107954061168761959237709905448100494797458787646454468167230366043588398172980802194883568990422004355730062063587834882585280259371611167242369398361598427007136506140465170090622)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1143455502731183456435861761287048111644763196685428236,2297874244812247170029719922190,17282514677053410103883984028050959,19797533475160510240076926719239698,23042055352555132662802367977924115,83083646369913287366921568327295608344,85080734083962072817891212690069268059,850126276729398003873919103618080718301045110111348319,10385831803404314033098185406981729,2270613857345540795815612733941257085953644,2268138293475400806665931466356,6302382017585882362294930942064118006173742818551449691765,16876945707096785960011804034147958,1350381345688569809249090585069086472709753,168831915257435096656350982035706881795,28558900489821015503961362915043085,769331914254901285074260882617543652207118388130916251,1219699624023916409071173391831347541878687,1267801728500530117955602392992,85080734083962077393206224299293124515,150218342266450655259886865157568472997,127621141819554637985848484439170361255,1901694739825431200318865024936,11240621053782447811093171328805146005700257705,310729210013405725803423659,310729209581060161575856044,310729210085463319841351597,232139881000296830157072302,308311357635548745169905583,308311358410205264472975280,308311358338147670435047345,281713809678976314161244082,310731571556935130815670195,232139881108508578425087924,310729209274782401565829046,20284766925617835291709929013913527,1399410589633207689896656520353733568112568,310731571556935130815670202,310731276336972357424916411,20528066682576998107303284540712892,769334106730538963967820837565336625277033846408128446,310731571484877536777742271,769334106507357284087256498412575571500906765758670784,769334107131952377541372054112979554184704353515775937,310731571484877536777742274,15578703138663398519048038166570947,154209028436700308670614851157288298436,162184396411409803908037656135575021509,8564488069162778962367662628944408532760930247,127620736111931769593753142673377601480,127620736062405704803730866324807624649,10883809125953172968797675041132681910848333771,170826487863568601207240266551954253772,154206026224077914612532754993582057421,49419132249638497447973858191967192825593670649288651389806550,11151712107529240231471714259786037887571601370,2572473292279066404251112576817297692347851539070600086391488935179311848628356704776049310562595418791081659337659951096,127827554267771089845640339276881522906836097626953286006413932991605341902647312596248575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2756574302707266276363942968587725655939624125184070908928577855477285232743739904263915866427100621034890528183512152040504538895204997858108724755436037675179662929672787615586429294661199597338631872711980903448817629219133756774183763370112062454490577588373595036952524468892100908390589724368433350698232258552892318148006313591253515465489016871080780321871323243420864857867140350638082019334391411606607361790012799620279880869098216504697255694197158250644479055233388474479989988313811215027591103654143361277815825866948258728374907235327046942153949814873030316623960934038673636492556298104898369671163919372970265406966639986437447301285745138839785645889554043928202277763715666670316166181086557559467446067925300974462079499504431520161874301086325483083369449237867536630085208209519546329891002576388099901195257708964381353962901492365687821687949304392677739256767667511563799594176746009512915142363994464121843535513135978965508102290573913786751936842147365407478772309464946046960363430696262306101520569393938550212710192759931390597188214437282655745738280720171931492399262615235457712971899980502458919883809249895505280174884380721654693202859724920540259055087018902746301236965242887748855642007256264650854099166592258337918913892839644998738988001587013081545629442162808893681622756547822577222875910150209114898629032360163651503313782998871943189485373635233398276887011634287057820184383660462196816094332115484277850845465848171856796156284371797718544887289432696536383662229350114176007096911651678019875894046847563425977840347695117845462817231227295236576004059290519201512270847278227499431957993282985676719054740533508356358485367849205282503908981442296565791589359787033253217825269266726450476494018144679041566508817836657471824296933667253436202037800284317632030652645023713646921885454515161894490900749818012470289570932661943788861776518979749521288376308407754219478129230860690123868625111948907775587656185385506072118557725201767397218606769018282375417642616550309140443809568187610787136389176469281537840109290682264074186602795171970722045559672387006579366360856480432490899083039311356843026547777046523856130361303082390207625463468865323639088200946132269492717180166132298959749450214180605857457463603334373841594426862514798450858182190281575417420210756730698349277334787168945682635292506163198013973793831126639476855457057361168827050950565669214020287939030691787264521014375037492933910299575319213357437358753675259981833909769032925607251752492938741113110815883039159626056817371314114757610354335469466611796527830443029595104059680149308024614148885120559515036806179591882555049819374641214318384891610504326986450670067440203344114939020046967105523204102242813840081684601083677508213453376010318226420473272160167097895186878210833296634926074042193636833731743551691880169406959421475062992628717461342130237749776028206049932873455438416994621466531024988420888365048435310894468681331340191796535790358987535052439525422350607576923710277904804663587025678818472392387535173628144362118516454285812863796811140132)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93912854798261386892926416906824642837625093138538,167501308057797132470074750266858973292,1339513577595002690590849740588904322443378,939920938442209291912350044526231836372641509143619701,4090307436956430621619302410360,3109858921414632362676747085945,33832327020620519869034866661992570,93912587189319004525666595925119597985669267236987,232140471170096582067497084,11062421990519836482704572960341127273558059134,2416723743319369188481472014465,2109692850107558309853258590396,769334106507460733250195050949579060632204423560341779,6302385000509162928275995000022321399047716736857963145679,51629137924171062708436950373378329060785635801532802190453230,4716004357744705469519430282055190817649263834183503011831161931416277010772484831702524209169681950794754559]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1593367862446858389965934790331307278087725521299375623987968612834561801066381969391479864778557257163927489590178814830006908179496819231774846087528780479850044321308239201093426190753135390220400392718038318672460493509563658189846715254904989630896939037894159257656728582647801827079917201290544029864209444086082731246181463277341864461477277504090799513715872449826378466437165610346785236843856070995984596089427618058925409281418836496859899584733274170934599382855383766950487478003282535798137114330071658158656516880394424269003919658731372268084248978526230575577138293748819332865923421959821652859071552221700395828425612243766923082787834414758187304189220389626139330099796466139217422709234143583948961686975867912791746512731022219337971950833321583238738014168047528077857308013795486844106729579002389193958479807036324680695838816251537058473771474652149729845174034975062097552517447141171976454504065619767546859309821640505230794044823134832567071748672312017959803850079611570634448520879922964840866321907399082256693354932893493134058567120078646795932447937485463741486190886308523126938304159639254466775923211851933063195556908873415663537244198465643402717460896231146032154490790440706401197977346942568757521856735382425610186012670238112655313915709105303475231727969290388372053582509187419477327868133237302927382742615710755432332419550183682445098465068883490050135326057760179125356120831151099358842633354713451227008573114708421268182206927938117143974048643305212429492508433157836661632994734399023551807227516280946854056876540151607921816992336358073253452520443159507632112684021799196130423431447317693311109896012922522035081116224854912354908588629862491296704748210775061501175375137234961891456140473579726301112468245961206522986391285410210500781491705983697515730265278354604626625884683398012368008606932226588820508231560888449780463000638059353300357329423847697501378529149623758588529867200813329532494766849397977706707995252057877987421351558396143315596414772364462950592417705779697188480418348807006509694690423331368709256303062949438450682784902088958052661075880356745826701836300475433474700825309270400569838370387400397038861379010088882354839172842914643452928932279240492525989058144594280048725860168735773629702773543993611682301839084125461076610997009127120556721554953212178133952949923300646536989799030044509850568704068560891719778022063743522802444722502756536663381441456119005761279247201211459032879587581460687932164105672794156087550078921555523621936309533071133865804526725558587337999161757343671706283968633949025259939769626858077727102619836306367316881501998054472622659184114687482106751525648859854964281979045883121375274878322239585124075626759584878631930290597595523420037522546116795784992172360175599047347831611101)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [18337199983697589753401932745419328,93911471977828522413963009713044405469119417068224,15578703138663397654268935895526082,11463802731668520832232547676549418177451174879,11463802731668520802478465404194164929582771169,5575665473702500919463666415551081361351420901,3464721778320869575209692887824896019883409000579853541200341375036390,11463802731668520802468786913871324419445402599,51628377710592321761220259295988911167897403425314572304428008,11463802731668520802468786913871324418640096233,28383378299914451213335679086421967209545184753550739418767516920154205162,1047161830891606379819794910095179689262252724355488760343150312937912093519360162224757418995,127827432643413426355174611580564505252458504022855570261424620772316402785806935214664703]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 24038269138506190883504476847785677769970395454626705121727632540027073638104467415632740400909396952354246378839134632313388711594960278253711027517367565829707320097273737185542998388760703292092376498509500022799810576709945411851137326406219076689022696724514673286282047289576480053102577795865247035891463065607218840735464068571287638398913800999293127901536178585652267277763713258271326433956780161298739448475999363647921784396147841262746763869006230403903592784141985846388130926063022765828845024778442913450711830348136591827026714048353287236988927227598502957735256068367528654977393346467345053878936735322859530425372439699209729143136465349306833369155244803409045915231691785390476937449027366709250235221304514178372501886184118161831827104557606667205587120204092862138408083072420913153936981937030236827984250756810165027910784094210046886734237955466306016642144788742299843711241367288902452123212682338299398614213491054509524016883234224576583368302467347655222234981956355935621261199715473809424386037314580202597746098070748768893192719166778011701458936658740462785304399115757370856172425045516153303955569452617436981040170766893979540969574572750791276286978253439314734512341828427844455380608769576012821563774655948539925077986091572556045059955735922923158226411468242969662888299987476775462109737239200429485908867292297178937473748823952980602572216294942878652543658219259842199470576968678995484436821623777351338185838346294482058359048285661308707908123473853781594186330070819409468051790647738412255409688797372690636050511421438286935764714379301815447804060050675149869542274722017891289720104516522201053859681257952440299367199601421740835499279145202779825693917881821995711198900719237059005119927986186709880403604936331677101912972710693195399281905635845697154736008025052148591454503034724774957853117322874188810143485778321073854947464223436010421740298062522459619045478176296387416414394647868898081579265025892691071401466331016244013620811780323144229030841364610258967452178366957663874153330389511560237340600732024133168223210265623187564453400481646117450849317964207277681811084512965707633244692818528577136228888260519888596285688720971972982037212860675464253327556940301290176211944042893363211943677857541570936399031552440714883960801684522125530152637194871175653874018052168507144461400716348121314909168752747747476172769357355811957092803946884471960453084433766523831231826357022963830498864168222219718133328852270028418386758483638529033929926069776726690715722792371686795238589579369665356648225997785883106716930539893205474246068856852882655541026913634556716631619973297531659373120122407123354383156926942153199599650546554421082418905604397777928210164177560958270391391389457132954154887233757210006582818600325433433694409999809)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1399389981893129980770115590072183156551089]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 434 s14 11264 (Replay.Compact.unpack 434 11264 465822041115599770816099049574586214425344588918632062581326538578153344653488644043112573130448865111795248686064634212027292321139123902941079152770212045922296671941351194297567031263366058877699324913395448272321492023380099339909660625101399907221833402087131398430130910568353384687045471632474075055087728488018245467368333035594837468620998359912908255339310945477511922384824282825597670007002262599639526683332947176319863487398004639134143798815634478901140401028093791911058993809834015580098761485046206606423914957368872722097815502794586108100772508847619419391411414843747018413701309872096889098698200594130125219891071848275432861711400079865693301644539192923358222912887044251943326380693477963913615865933098479765529991002861738423034830420282870770429588248462160534743507223634215249336800400344383810280225788795451877645807114574381827751025006386214775632800752881970715482631454061460630623860113832014272452165885038983359387888498540693514259182455863603984711526388885905923824838894097905520707145013689350854864743071753934398314468527400649706181394727866002518575712190024951260213214254575610023101202538999186003822634029641457909952806910797993003991473936224218634999877235188152009211664457383282339098063417898158243950802470561190934334167682392827482319826216557296047451652553694530588345126288283662401391023730059095726899877833624357023327442872126229549076415211733929881184460061268806947046483927206139584904176630005344629114548427816033910127037447427995449916542624335892738686543781190138809345663257931629748896880706057931251080272056045894446474105149520792873901113603953041295244493586965505853073065788756168540390430605895605109948759302505174704689369459443533505289969028406380628389038594764343388731287618315894165553864274444808969432493506802897045275488327130656124108243322809773971974608155671233334125354586739290336881092757864148216051537376519964585398538905694657599234755057875448323373319428804798321336749131193367021604079370487580160906271711746371387254449864699526901234176774923653593731303259973009940233753836858686463007948622058008999879791135854277769406884178612712114159364550341774009248850923075677015485005540892201003937654856525269840173393946398264850074421313461624177032019595077357022417136074643162709587061878254344242383193907046553249993041469037398747736513810468196516545611660626350248549724368641679142381928808110051091898577038137684834937857900172992424345565314448879130400574404447410910234386333520547083096527705779279106434204689147335848723483428654845981)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520595442829027730227917893322369583284224 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11697
  rw [show get s15 11697 = 231584178501592337520581971511847782520595442829027730227917893322369583284224 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520595442829027730227917893322369583284224 : Nat).testBit i → i=29 ∨ i=40 ∨ i=52 ∨ i=64 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520595442829027730227917893322369583284224 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520595442829027730227917893322369583284224 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520595442829027730227917893322369583284224 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=52 ∨ i.val=64 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
