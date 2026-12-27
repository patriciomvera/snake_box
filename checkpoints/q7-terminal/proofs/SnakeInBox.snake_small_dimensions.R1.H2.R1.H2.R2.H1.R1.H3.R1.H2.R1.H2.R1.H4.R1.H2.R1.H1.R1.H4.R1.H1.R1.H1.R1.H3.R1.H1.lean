import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348867587))) (.fork (leaf 2348965891) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 90719172731011) (leaf 90719709601923))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 84122371432581) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 6198790635083801870468))) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232692764675)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 86321394720901))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (leaf 95118293049477) (.fork (leaf 112711552966797) (leaf 1171471)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (leaf 7600842263877932630150) (.fork (leaf 18143082831885) (leaf 97316511015049))))) (.fork (.fork (.fork (leaf 114908697059465) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252833928) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 98416291111043) (leaf 85222285795459))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 86321931657363) (leaf 99516071190675))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108257235091) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210760))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119307280507029) (.fork (leaf 119307817394327) (leaf 119307280507017))) (.fork (leaf 119309428072601) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (leaf 1269787) (.fork (leaf 32437673615379) (leaf 50031738740763))))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (.fork (leaf 87421711769747) (leaf 120407194837147))) (.fork (leaf 120407060603027) (.fork (leaf 120407194820755) (leaf 8043618172539877081226)))) (.fork (.fork (leaf 1286173) (.fork (leaf 103914654638235) (leaf 103914654638229))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 105014166282395))) (.fork (.fork (leaf 105014032031887) (leaf 105014031999119)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))))) (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 53328528793625)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357631641))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521357631633) (.fork (leaf 88521357598865) (leaf 88521223381137))) (.fork (leaf 8265006124671624741008) (.fork (leaf 54428711542787) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (.fork (leaf 98417364983939) (leaf 124805644050563))) (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528357404677) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (leaf 125906229436579) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 88859811120682653817520134) (leaf 100617059360931))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 58827831877675)))) (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 129204361732267))) (.fork (.fork (leaf 129204227498147) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))) (.fork (.fork (leaf 103915728511141) (.fork (leaf 97318390243469) (leaf 103915460010125))) (.fork (.fork (leaf 130304812884133) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 105015105904807)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622097) (leaf 35737416605713))) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 132503030849681)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133602945163427))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163411) (.fork (leaf 99517816152213) (leaf 101716973625493))) (.fork (leaf 134702859460773) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 105015642841255) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 136901614297241) (leaf 136901614280857)) (.fork (leaf 32439015923739) (leaf 94902964506261946789871642))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (leaf 1548349) (.fork (leaf 35738222026797) (leaf 68723839311931)))) (.fork (.fork (leaf 68723570860077) (.fork (leaf 68723839311917) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 139100905971869)) (.fork (leaf 139100905906333) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751483038) (leaf 96716463925156082222497824))) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 15503777927))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 57729796874311))) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 51132727140427) (leaf 59929625469003))) (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 114912724082829)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 132505178579145)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 8265082710607389065360))) (.fork (.fork (leaf 1728595) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))))) (.fork (.fork (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139))) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411)))) (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693)))) (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (leaf 139103053766813) (.fork (leaf 121510330736797) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 128108608413863) (leaf 127008828350631))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66527500738633)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 136905372803303) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 9150634525732254580904) (leaf 1925227))) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 130307900334283)))) (.fork (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (leaf 9298240007368016167084) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 140203907735787))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 140203773452463) (.fork (leaf 141303419363565) (leaf 141303419363505)))) (.fork (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419347121))) (.fork (leaf 141303419314353) (.fork (leaf 8892402629997261095088) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956283609) (leaf 141303956185305))) (.fork (.fork (leaf 141303956185273) (leaf 136904835801273)) (.fork (leaf 9187586568371679461560) (leaf 2056315))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696219))) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768237) (.fork (leaf 141304224768189) (leaf 9335178535360133824700)))) (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 9408965512754617893054))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841377))) (.fork (leaf 70927023841345) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304359002353))))) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 141304224751857) (leaf 9482770506747171569856))) (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3293443)) (.fork (leaf 3416479) (leaf 3449251))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3547567) (leaf 3244303))) (.fork (leaf 3424537) (.fork (leaf 3277083) (leaf 3326235)))) (.fork (.fork (leaf 3309863) (.fork (leaf 3326251) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3359035))))) (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425))) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3506497)))) (.fork (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3162443))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3227987)))) (.fork (.fork (leaf 3391829) (.fork (leaf 3178845) (leaf 3211615))) (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3178857))) (.fork (leaf 3309929) (.fork (leaf 3178861) (leaf 3309933)))) (.fork (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3539321))) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 67))) (.fork (leaf 195) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (.fork (leaf 11678048302) (leaf 12080701492)) (.fork (leaf 12483354682) (leaf 12885426183))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12886007872) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (leaf 15301927012) (.fork (leaf 16107233392) (leaf 16644104312)))) (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 10201686040))) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12483387450))) (.fork (leaf 12886040640) (.fork (leaf 14228217940) (leaf 15033524320)))) (.fork (.fork (leaf 15301959780) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (.fork (leaf 16912572540) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92368640737296) (.fork (leaf 98965710602256) (leaf 105562780467216))) (.fork (leaf 123154966773776) (.fork (leaf 86871619387416) (leaf 92369177608216)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 102264782405656))) (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (leaf 138548666662936) (.fork (leaf 92369580261406) (leaf 95668115193886)))) (.fork (.fork (leaf 105563719991326) (.fork (leaf 123155906297886) (leaf 139648580960286))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 102265856147496))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105564391079976) (.fork (leaf 11274936360) (leaf 13892911144))) (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 105564659515436)) (.fork (leaf 98967723868206) (leaf 102266258800686))))) (.fork (.fork (.fork (leaf 105564793733166) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 139649654702126) (.fork (leaf 102266661453876) (leaf 105565196386356))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 131953475846196) (leaf 136351522422836))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138550545711156) (.fork (leaf 105565599039546) (leaf 116560715481146))) (.fork (leaf 123157785346106) (.fork (leaf 136351925076026) (leaf 138550948364346)))) (.fork (.fork (leaf 139650460008506) (.fork (leaf 12885549120) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 136352327729216) (leaf 138551351017536))))) (.fork (.fork (.fork (leaf 139650862661696) (.fork (leaf 15033172047) (leaf 123159530176596))) (.fork (leaf 125358553464916) (.fork (leaf 136353669906516) (leaf 125359358771296)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (.fork (leaf 136354743648356) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 0 [8, 16] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),⟨(m.upC 16 0 [20, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 29] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨(m.upC 25 1 [29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 28 0 [24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩,⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 6 2 (by decide))⟩⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 40 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 31 0 (by decide)),⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395474432,9395867649,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,81366276542477,46182978195470,151736094461967,81369497767952,327691245096977,362875617185810,362876690927635,362878838411284,433247582588949,433251877556246,332092513292313,393665164447771,340889143185436,217714846175261,367281180872734,376077273894943,393669459939360,499222576205857,376077810765858,499223113076771,57720213541,62015180838,62015639591,62013018152,230919187501098,230921334984747,230917037920300,459649822396461,477242008440878,512426380529711,442056560644144,477244156055601,512428528144434,512430675628083,477242006474804,512426378563637,398961164933269543421546551,58794086456,63089053753,55033827386,63089512507,63086891068,34536232497912903700542,204530908565567,239718501879872,459650896138305,486040249208898,459650894303299,486039175204932,521223547293765,450852653797446,521227842523207,486039173369928,521223545458761,21745864779,25503961165,29798928463,21206896721,408630210234900743977504850,32174977212080062009427,208931102888020,477245766996053,490440443531350,543217001664599,477245765029976,490439904563289,208932176760922,204533591281755,208931637792860,490441517404253,486042931925086,490440980271199,552014705430624,490440978436193,552013629591650,34536448719079703908451,244119770468452,230925091967077,512434434576487,512434432610408,508035312357481,525628572143722,543220758188139,244120844341356,239722258862189,521231601340526,552018464051311,521231599505520,31947657329,33021399154,31408623731,33021464692,31947067509,31945494646,33020809335,26576785529,3664450022650534889795930886266,66311590011,67385331836,65774129277,65773604990,65772556415,66311000192,66310475905,67384742019,67384217732,67383169157,60941766790,60940718215,56645750920,302267762492004626020765833,274910391472266,266113224183947,266113223659660,274909317206157,274909316681870,547622564827280,547622564302993,547622563254418,556418656276628,538822176313493,538822175264918,538817880297623,279308438048920,266113761120409,266113760596122,279307900653723,279307900129436,547623101239454,547623100190879,560817239724194,543220758712483,543216463745188,279309511921829,274910926442662,279308974002343,279308972953768,270508584964265,560818852565162,556420268658859,556420268134572,560818315169965,560818314645678,379611858025047785011482800,3723878398533908715133967536306,295012731564574974149791924,2505885644570463920013420826806,27451673835331179581627,295005647204103767823323326,311907879299243541086212289,23909610725211147210946,2416152772,4026765510,6174249159,10469216456,36780085450,38390698188,40538181838,44833149136,4026896594,7248122068,11543089366,37853958360,38390829274,41612054748,45907022046,129756063437023,129756062912736,402469848453345,398071264547042,398071264022755,402469311058148,402469310533861,31289353326164871090406,33650536567599693697255,394124871286943072905269480,33945864629959086248169,472847183614186,481643276636395,468448598135020,481643813507309,481642737668335,508035851194608,516831944216817,503637265715442,516832481087731,508035312226548,25962752060549764262585005237047542,2357267556681259372349974155511,2476167837747515523381427867897,110874169594,86178107643,37635807919851809476863,379619974628471217820340481,379620269776376397173166339,93181881081063554290827707446968378520659747344646,257527913381994995692802312,2079954478262363281442927644937,110876397835,20203726429766389912307142815322385,295012141304800008190693650,114094936339,3783414369405650210799482769684,461828554846805744978694422,473913975381508598435877143,2476177510334555939557612818712,2060145022143449308805405741338,116243075355,3733781910583041524623104545053,301056917940763964056211743,291385511383846930658562337,36750364204313750999331,461828554846805749273661733,2387033736919700929549111398694,278084965896596592349352232,3268312835528038054057002471722,102286266670,113023684911,297423793991242605182685489,3733781919438559667069225144628,28042366043830084112694,229723062631056051436032311,102284431672,3773395991840173693419877044537,696981374102783336584288512231770890441018,478750269027835068952154430,102285480256,162185370026511246986551563982979010882,27747218134252147839300,3783299521305122794240196153669,2466236504464184582819367489865,470287788290532664729211211,67797605706495997883648211980384342352,301055294375075096216506707,1992894264339822927009259099388007521128792,3723877189608053071708579172698,102823268699,461828407236833154376339805,3763492480381354750471275680096,10304702164991478401066422056653153,301056475002715806500065636,111950074217,301050276302176920407773546,114095001963,3723878399419406515654096589164,101211345261,46773449806549502104435078530350984275945695023474,2079960525695456527984223687027,34536232493505190302071,2466237713242430244858865783161,3169281252668854067275066937722,2436495720376259463441191571835,2466273982050450724810612576636,308303240906033336071000445,37634654943360616010111,696981374102783336584288512231770889916801,302266581756288516842918274,37488324078818037895559,37193104116044647141772,301058836456188620449812878,3773395991840173693417729036687,70456386216624323759461067773664432531,115170382228,94768238997,461828554846790351815905687,30992789678531565930422283925426584,287752387290192786956325273,30830520495764186554687255288385947,2436528362258832773967503987101,479948568225676996370370975,101210689952,479958604479581744309408162,400169500385016218778800547,70457359891139638563532955323616924070,110873776551,3733781910583005487027845075368,308312981777792938081489322,37635771961429442105773,696981374102783355927101626065835537732014,2436488466673677722497690833327,1257898213499594034883698889138,195868859424670205243167155,3723877189608053071699988222388,3723878398533908688737902825910,116242878903,3763492480676610742045980365240,2416716485631858351272060948922,2436495720376259463445486866875,25962752021863695313052498836361660,2436488466673677724694029636029,3783299521305122734857977958846,102821302719,696982703330828645146361929322973008728515,696979375635865440794415236090395400507845,4288379048182891887775764713928,31289353326164871647689,32027223089113253712330,25962752021863695313032711385387467,3109780340941191465814249509324,3763492480381300654491941310926,3763492480381300689674971222479,25962752096817538850997489246409169,111947452882,3179160593728676871368181158356,36749337333016075899351,3109852885197285618142229107160,257527913670278155382723035,257528208872226530263994844,257527470516024240295743965,33650104151658132509151,305885979580639835958940128,305885979562621034839183841,305894981663805400258056674,113020539363,295005647186089369313841636,20528274693986792055417305246896613,461828554846790343225610726,30506011840789780320504639868670439,2416716485041508486718147039720,1822468994867658184605565194729,2436488466673677744486849548778,3733781910583041515824864039403,2466199027616526871086307971565,30506011840787714231125196656087534,388084079850297972158829039,163514598081719703039442570109407990258,305893801864919384413311476,34831632655246777520630,25475944477188039748974511996178935,111949287928,2466271563903663596975080739321,156867484428278604078075700368811659773,297428516934256594264887807]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5842557072758921729209791921380050262547074761614980825504055666396905683154376988377875983683267435439820946683141334643063561306984993796359235922539880348139854473463358149101332714462096131391519826004092714317110281843138134600240407734878094564448704074384389744524390879026211081841713462725700050771922760771429072307079556998713543984803335135287650178461275860565433904912677800172244454383676392938750306652730659469559354665052844303458102532410045074173280651663172640655405344835152846426852263592597760533267848634582615095053182098491124796914194578937692162366300187023847960695489664894489248277556432864190274259288379956783629398304220441597194066481082178651854408839292050313734556721491579751055908005794509700281654821061517496047166149776468375650159699409867687516115582156627507521870618019226821062075901996263754930904953334409384355426534258177587746897126040535816922649098513813205228885327366639566611312631020713842305719032536872063773658994232893292251686162410761015674031240477597576341967545670364190349290371414775088840033170968493574764180996120593416273424546714893089666097876250741401057359617415111832729516068142362955205518365804141885947829398103640795564746448801579217737399284817819402357359558468165372403400320285813075564852660244201463791513147886958498891394384091940789960244549919663537421413298834593426260550494883392116567511820486835994671952198192010328027926772609435099431394698091927374098828156569510347877040877561322397273126030828149039340931523457308064962274003327062518818174687935603596472739503746075516556963462834462628014889827297753881820209278860333345582342218956261980231518700580405647385638155503777147985194259891618965801090835567238037232959984081439201133775736795676936295511605233090925480379084297099555472376157308702286899114744060634725651822490200405095106382911501633226268175932773198608818963517691801523133200059368182646111815784601013927256201389550047596194455971136493516312017255979125690948265528817630090171164722722856134442101097846692068744143162846069397918211543792424523976415803045990490693535791795060500578662299319657132489392211759907990281041557895876976721424982360469814209511531456661281108622113137818588667577740378871044418300654035472250200563001391812607865704320351627141487320885545387606810329440607934182360916530922299062676874515224844635683508673658043594469258770646967595623359346927356218999436128990229614833936609502693356033238670450951152373357478780315475458427743866155741003683119940389250641519254670469909797753078284439363810329783221242990488842346792478664406713232223464623208964873330258467844257444078434876323049851926673133933196921979744081479986371364731264751925032060803371141367987599184116998593010155449209425051547938844091914470571186840122269599551948899470945110478444283794490782689850947345645775347258808486072400136447344341862223593507044916232506503094895523781322066334496164735744675589964318465568318540657599108126804104336588845773249952016067060377532870535461596237631559484185415170952220712636032425263866751317716208178123943168289880557886565240649010642675824987671285977404109015495096670204994447387230824240411645505822014649833903913674857339991058840193490017783082716958679416036366292763725650584282203310498600596651609633473478339046494450303532824145701742411875900466149221117505505667946094982069230365204662337059793554758153969378074039668163466809189923214907787818836309475917477939712388971181156438057180037803528467357451992011421952490282877900641334571211314022957140401654828217618169352528205453100460992102754061940727012373453536338703048658002434248262416981224835304590282845728449866092091459054965594114659966722591589541131357824079023249457974012677421180541916989855304253245879173998734464432512220496569532763434280126019830907531464058138561940839641287525170234656937444298775122366081796423820940637515699108870353814685369205546388652990856223716601471907979818280464224029641469863609366244874382781539203452952615871963871413463002424998529640544920757721317268632963276401973588210950711430467878064556497556487128106173514284755211373697119921417561433628181675332165833308454054792865334971763696832161176781491922701921856380302486547677647492562660490215426)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696981374102783355927101626065837685215745,83086648750900355681845256572353122819,252695751842387430690394629,489630011036498777707057675,3723878399124258614864468775438,70456386216624325530816945786311741970,9317956058027188911068416241286539404453251273538647953942,454574999821002989960434201,379620269776376397172642330,3783299521304906568672933286429,85080896283817780883480220993607143966,6302337110022618806771464152812942037513215936864216945249,2436495720376259463439580762722,23909826915584906826340,297423793991242611088888421,28337117550869238256231,33649779844097590301289,35420667275173707649643,36601258895891119215213,23909718829193849737839,696981373615926245292694270235690526577264,383168100815253521239532163320635263188547134939370097,33059484033738884518515,23909772878986988360313,32321614270791040504443,37191986873674107359869,25962752021863695313034906650055294,696970071039894946381681397786508253991551,37191554706249824998017,3773395996563116707419159270018,3763492480676610709047746138755,32026394321216353145477,25962752021863695313034906650317446,37486702611429177889416,470287197922664710911758986,459410703171527897864082060,680637185043761743939122031412482794525327,33060384698677232177809,28337549854633500840597,5709671416650001142840272022768066078206071446,2466254643221563339705142219415,2515764992124405331381382812313,301058983453581488350827163,308312538371269263399064220,278084522940468074709783197,2218658173032152630233998299806,2387030109256473972392024347295,2466258271770738309985568297632,2515764992124405432539136922273,2218641246004390487587191788194,2278072040624234737382498505379,2466254643222374020623417741989,3763492480381408751883483222695,32174472690159508329129,34535655966782998516394,33945143970446965805739,34535655966783267246764,34535655962384952005293,29517817271173190390446,31583672463447323906735,24795162540335207420592,29517817253581004346033,31436639013189729227442,340930363327552033328272051,442483380261475680100225716,355439244482730615270085301,423138205676134613663027894,20203726411630140624105970412556984,305885389230775280165753529,257528946796054668970463930,297422908529495076428681915,19554540751508868847439789883134663,297423793973223807016080073,1257898213499540007081870234314,3763491271455481050856539722443,3783298311641415378067088446156,3109856503562975099229216084685,35049271596843900279592537636475598,493257378863210619048628943,4090301396164705704361229619921,113023029970,475123491568991181428036308,479956833592163865285169878,484794898125908214825685720,489619974782594029768020698,489630601404366731524510428,109799379677,282920816586794549789332190,282920816586794547641848543,282920816586794543883752160,282920816586794551936815841,282920816586794546031235810,282920816586794546568106723,282920816586801150348759780,2317687330660261119537037185766,2317687329479345239639475884775,2317687329479237153246808380136,2317687329479453326032143389417,30255578934535570723562,34682797512225863111403,4863953572553265902,24795270626727871910641,25680894486251025208052,32470161148247404024566,1198451700629332496592531133178,4169536812676645655879899419387,2476175089826333362107297895164,1723415658132555312354313900804,24795342688717003559691,295012731618624756815860501,2505892906980809614469024879416,302264220284781501363098457,3819512132756706143,25962752096817538851023880478266208,2416735833167861145145346495329,2525695107773648276458404778852,6253324199153043715372595002687889431158948277703473894246,2416739461273719756116578145127,4576066273292424043,162184964378319165392880931968048698223,308312981777792936201655152,5709671416650001251793502589716905819424723825,30831778316589461103425851427263351,270825064199759061132022649,252568897961699838828270216024181183356,2387034944959824488506250761115,286545674791597047582167965,249913038346299138246847887147439756192,28337549850234917917620,155537688445777277236064237862169875382,3464761279671095423616818689481633799496614815328405858325556400231378,302267467019820483630142420,2545499734240176183113789084634,308313128739137215874208732,93181881081063554290827707442245327424675772634078,3464761279671095423616818689481633799496614815328406074518147708490724,127827432821317122034128853633326249724029755232535784173048678283851056456162952799851519]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 264232905358474149064739516164552124995260026478469421056426902078357365635597610142853765425238313555096273783609126334244246292454348641420257601069365887080434815545170537405144107557893250596250953129089019580182077176982203076365785244092163091713195951230150024559558927923518734458300853478710348597018495788378597541611944070278923165077622595094133490117819878359628753061219825774735661790769831137880953152397467153669766948276485769841436058383927257513373159167279178910353872988069167765945829837760965537805812830150127521546403988254561526722865172538153201142298577330025559212686280118476837025597684962274383211162529233618771769702396062744557247043414710417957220851506246509177083180976716276306582452761234593591358341272610570509395621779124854531058767097256605675264177542588771981951268987760163419224049688170423183477479226579118552084272960116324214083721062919640695765748880044064293076835027527417168604785816361290076132191136828062817819030438562606254697556884976224195985550509693993624404495149573715030942409043916923815294381877224368109372985606715706989193667690027627284502603309023712075935198051265447383388214540333028262561116192609510091637139872197592048357642299201137367461944852412755866503870634966049631912013360681265069868687914470380547882482338846451730324140055372727832806168463389456995019573904896013832810110585919757836235935109695255642899630764457057359964420731226050692909743660315912982247799377232746856401040926478234495382539892299114772431128439142170106628043508708163258258483710431008471667819976060161477320169916548892068098933823700594058980555177426831425298499129479657270509026131135496902427233836511608770950983438389228325010882291017918435418685872361196541546355789236335133533473147103026511771788574851793842465968874243881976760560385110060344162426060670718995697168086595000374954052935091755295695229313029197393020452918147420080592448296677399040960250189780006942058468494491813160826492366404742454876501311945777743509221457870523529192736753125981718651951330871704327960824609207551230277024538990363864308439976039682591773728256310760480193741366643656041342539931812877070591305814479323166170197029025499822302657442761681461714601502350289788900014137814923322124483321508663668802406595511587346314255701992126626089121794888766415882382749995917389589631669187466168802052376907418836276861747564367603409538069190509145620836546655233110473097902495975119773587795668489703072188930706674577716945061353131630013813438434957169907002923367236769625815265076831269557695761366452052661870951590087721059689133390360511738274843745527561805763226541410302498721500173638453913227715082131449094322103412409310913818824758136406524242535582359123621112944312983598933504283008061741871806057015610868785264265677270907178389862193312954949182706903834097030841120861047131191721692103307939962482929035987367868304508580355330879903498569164363332124466678789988398915814628969461993563386903085698689934106720846164059129176346665262449434392747510498145872558104057978157568154734744637307945284696706417417288059602554157235838523051214215489777329187472519520822819028618514977605517890042940643182210327131215504415124957094224048879235157600799329149596309415953148702941751424573348589803191597857488530508370145702400707967171252094526240979207489753091266420515733817827901837261022372625311704488602045614524002788134811916342492399210)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2436525944407211570107343934474,1125555035717727387621891896995810424908734679542141991,2060145019929785945975989376049,34978377824552296485940,166173297343346817027320409715485774908,696981374102783355927101626065837685740606,218840368692951995351569491,6302334118695569880107723508093865048685694556427515073623,2218658173474874488003027539038,36306615475246240863336,286549955535124646797251690,3109858921414632362678089487468,9612937585880030404177053209725538007038655396531092526195,2218658173031323945910450525300,37045314008291889779830,295012731672674566862410871,2416724951802412882353000191096,36455018197933184128124,298634195532335740548813950,27451889966313866499200,34831632655242214118530,2278072040772331140514298729603,35126023839124121130118,18174940705654873904148093716173959,25962752060549764262578405214033035,3109856503562993133419739550860,27156489905753658496143,1328622551013761494998710371054932016239760,19554590269110882534148563686134930,37192905966481298560150,259947093583189105867265176,461828554846816746537981082,3109856503120091105275994412187,291386101481408735602807968,301058541308287839143498914,2515764992124459475734665368739,11329998275099413043622835685104440811803907238,36602375944750834128040,1782836780018253565551082476715,207960034568794951560467628,3423140386208715950,3763488853161210035830299432112,2466267943767591037377671599282,261155133526676654541411508,222466703393909317098968246,2416716488878863639194500732088,33060024492055870608574,257528946742000473762337984,3723877189608053051911195858115,85080895838114635599865756829499790533,2386991415807583766335438623943,270826097397773511752160457,3109856504005751019983640270026,291376655703572692219434190,28558900518836120726619945607926991,25962752060549764298615998326019281,1663987281658921707677504771283,2387032521352044518912463148244,36306507388855183971545,2436557382677474330519436203226,34979170576848733148380,2079970197102013431823213237473,218841106670827709916255458,2505799807147490068256904484067,85080490189924980418096507144166085860,2337443590648406740186889229541,295005647204103770776638698,2387036154918913922263687664878,74445774203715786664649797383481398512,36749301299813494134002,2337449635720280714297320445171,257528356446190115056555252,291385954159734693022897397,19797969284462789789188843412526326,297422908529501671079777528,3179184781248305345582339822849,90989450219101622767189114682154341345686369604872,253908023169185270478725872963636598026,33797822254624552359180,276871759909884328860095757,295005647150023189973275919,299840317068524611945895184,307093871986212386994328850,37191897052389272589588,37192960029470452225306,33945143977044304172315,37193104116061560673567,37488324131611509560615,221259843753699925671810345,216422517107757110399341869,37340011494119845041456,35569556421802632582449,1663987280330666062377869645106,27156868263103848158515,19960278086147424687330798748308788,459410703171512495842432309,276876482798848542256010550,257532193801309606060922168,459410555597559907776632121,308311652477198167364375868,1267792054142494204109090362688,10304553583165017636569135665091905,8600633083084024112648552952436034,84415876746671973370733302711711667524,11463938880508502269018927886364352713759921477,763345238440767760225959042232198986003956471279392070,1137445807864647083870656279453923267145172274601891143,3179183572322485750752964515144,3179184782133857213492353766731,2268180609716298287802381243725,37340497948865331533134,253902993706008952314042989545632240976,19797890041790804217986280237176149,34536502762275232355670,156867889997223168094144632988953220440,296213834703536110908839258,155537363630074483623923312809081050460,253901135869125508853241184,2525695107773648283055474546017,1399410589795486789484453142734697555498340,37340209683300512240998,1842265156787323341012868404583,11374665109683054191172297397666924577105909096,285340734711847580704871785,308308849382854663074551146,10304702164988674333771660383982955,2436525943521749829174854391148,276871169560024181851690349,165508034357877941549331317120837096814,263573280728146656814142832,160191284663678515975019082395018630514,17201464286141474253042658635289971,25962752096817538851017276697384308,270826097595949486737200502,2386996251363792715008245798263,2387033729982698209564119111032,2047287610133040995634280564431437151081851,33059411971728812840320,37488252021223999968645,2387033729982662174168150742407,91354602577423562093195103583209363889705773700492,232139438260495027335861647,22433835080338885350801,1355837825962051556914609976451709145453970,37487243104964090762649,23319422911065019684251,308312981777786339131889052,291385954105731089848112543,2416716485041508486718147171744,2971186667866800910915966473635,165508845664166816708965218421824558501,304684285785520993186747814,305885241656822690489341351,301050276284162521898816936,3842681952546502449131768649129,11106805688902250942440939296285006051182646701,2079960525695456534581293454767,3763492480380958365525756188080,4278471909355921905637561996722,165507790830266260795410344107178202550,91354602577429544268510364347250232792319018669495,17039707665120274088873382851348301961787217338,224886916450593578097120700,17850382531872038398223483368838591,14686178065182070543226130614457793,299838398426794626219513283,217627899927345770741667268,301049538324314381729174983,3723878398533872686337485444553,3783299521305122741461758973387,19148912316906225125729595191334350,28883300214535330769677722660804047,2198841455831238706829390714321,1339503611224640976504080513083081382499795,3783299521305104727055732282837,2436495720228649482054496196054,284124281611710407660213720,1350402613336522241442871705946624800069085,914746799889189085788320324952079732970974,4011128832725897981094921377247,4040839403409636916887861597664,3921997159638240410497545672161,3971514761209655621493510641122,4011128842466787790290282616291,3852672517438259115103194715620,3892286598695391283899966690789,3931900670211633643501377426918,32129000735384866431295449568908775,914749458669699214114196137807873013061096,111664239264854285348731183386030511593,914749459643373729428114477731924622382570,7493731023891333137299940461641261956857009643,1862070986719092312114951919084,37340209683285479626226,2416720116099134412850043917811,165508845783010271029999256279255356917,7493741914255329007830958923515170754182452727,3723877189607782855722345993720,228896364911871132481412593016378446680477282622210821993188256101030993630719]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 107080540692804547222856148806555524146666959106361721479305478019905579202269749840302403628164063049536180348364359087443489154483778447124444482874925601190511925902496193906363230865008919237266776618300988901617740883847743782867298524294509650818196089178210179991153001265651759139790723359693617440818427884163509241698839111399083428233386268677891106843460143781660881016837467792872071420183723829944598680983705372103250257656395131912205003452528123407184821904031030941611799810044835622327321720603020018266246628560855284089956873253541190921153450240783794337847603131974547047696847239565343251879924732552138979514192172764865754420335936359674855760656314384881081794302120806606801543117498328159403314626631316176861264727059523590720953709912464684924759916184461143033179460614810077824815228602148562623853653976544070800336681893628840802399917659213297695672773471667726082377730772207363774828333694684195480039190548112024424090165750854411910311016694592688773502572018664571328892047543057351319918913543640265282600609536949822168207195353498767450073945883699810061207173821801780749660320095729215929787595763435381035394791843050698973567838443947751306233845252827691273187671933840508002467540682298263204713943373313850596981585086309409131061501778027744620767502167664818720825840648860221805116086803876068131639000695218441931418224470065328697334630583564681307491707050611051253739936963798749812158378012156983608177989062119827972428242568269136506638966328990271061470811249205871710305516089048722773923715242610116601957797106350777336647202788134234841368831957194011143693528499616167365021404762275201914205320873108589633957021543734645923652434589851678563659802714334833027661097645873210507218171498568275328854846771554645459377660532797344846202468698011229894287791952983909928136566967562713483147080029899164855848226888064508991453294803469918820994012241472632667145567995831918804800126926532220082298052819477360696567554001023158999285888033337980692600747951214667420845040803225689820115317168172226304088040007022553394004717105395969190039771186505120266161846126352801945473407357582906116742828077571354357497652965534816846272222725951764035748552549664879417365107153029972626116771081008599005438258039147734827234688526807753509957213058684847025613440651755030102922177829204351851965839310164847599254909207809265484840872559785835610979144895890100266607537751615275374945061686632574180537839861186248957519086467878703360090253356781490798389300471658546200495615735096786246308501058382155951728770949086477006481422866024256766796576621473280221914994447209993203910576013974103217873993103915037965673674196769378681929531788137022616851891373064253423717700621036615454452604441096354904614177165330044220199734044868171988375342984162108775913576618139654232008708589911105858633884123755807259623854246754951403446720758414908755001960701285393326888485821831409424086177687449254630147115247498671526026573871806139429778205948231483286169713574003253353228014663374001825019621572891455892540251504704145769899486338865583451686982529935244097741915528182103238869363158370624582720173180896040855009563744578445583107581813960507756861150572936562116083239344945740076027648904427411181091850173574178592099111063829118712939326335988540585147110925241565985301196154830257759405205957332502877626295151282483270937843453561802858394568734269546009204426193648165678373226242327217819850734449284767842319837968835107237170461129597304442330284455634504925975169359082385129678738200870501575319660151784634265168743410413003425775209134573146201218539001795690877712312716230459325247134365890523023708709590965039485224148814640635048035175776906086192077533762941524709673837302558646467007890008)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [299840317266700586930935388,218841106670827722264286814,2307666527567966671598116443743,168167463518815840860728007307545548388,769333376291930731295709330086565721021170014368306791,28558900526089675608296524681811561,2109703727635435256167126373995,232135009762719116714546796,3179183572322215534766731335278,2139382853850607218198875575919,2456330563051509231603507009140,2921741598154763339183692060277,8386082106245224822100275649173363821840176764,1862080660191720613992047613565,37635645818847963879043,7493709252466314694716516596984321748779603588,270820635972375050818721413,33059303885337755948679,257527913670236370182444680,209168962190062738281338512,18499667235662476670417514005665428,914749459156645421378929708885013779388054,221260138991747494505649815,156867727846897155285295531647311287963,36749301304219057395356,209168962190062738281338529,10526975423375566454110952390276311555161462434,69428821705722841103953421721856345960000026580643,301050276284162521898292902,297422908529473087269967528,31436548934595548845738,86236893438087927687913492638763161068845397186220,5709671416650406791040807536913847425306728112,30992789678531565876379096182625971,1904773561637985284470436037280581760407473190772144788151213112138210637530797778,6228816243121226863909629223116287410403103902066188359393,3356901742527670911591802825332946752730278695651236165063626519222037,218040857139073850306188795400625805880317447352021162915212305255532315547427,2436487255533473962363150669606,760343313363815762209862127097408998960248588409771899,4107749086650341245,51628672045519331702406627822274275394466506069251157770115014,422944692965551213175253944588286330613820905618529064033312839638,3464762924773795538331680314050908066776275236121076483419269577840622,232516303910886879563199760287811652573844209420455119474099100219085268719605,224886768011729934822807546,8578357879244304350821568008070881140332354122165374082414257883751462650443324083428973822089215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 33353119025756493608821257560040586227380602581840685571010063090030207794846793827143347671732338955652368786837000034104940071311763034929806688431159149907109445332783960497699357659790234564770844801555516707851665294439907576217960007978496318689769627815092814926033954209372924603936701838905481513528928608375096483482422420269247547742901448574704030487969953514293753433848437496717796289484105619340669819439695994220420596281816251670974500631839929117969681494042778278504693183214231334365771580066215678950595850115842971643641528544369830876856446547024810033149466187193769929157586048523032054896543751429654026149752467354751618304468572078658339270187923778215857683198347994911462730640460631163078191412334051761476872649850345837383542510092966501665768266665362025068939420463193988502013677492790077082897143722445066982017571327458954812525506275472574849116145282807524710479515243499625889375470719205506183734391704397109668619167232302839144083693563739707293437037673610343378076610011124552950461412886875367581148685967641710676755439445876241140206839321000490644674312293062713463504232279940176350354896650363339900833069516503670941702648283164520190812390466724048374371231440310717271681317071098536238066139743360151434231229301953297017024873814754315609484181267554360892689235512786276768481663176344322902581610007464409750947220184379434459981233739823424962249651033805658779047089364386730903303583919294143357710442034918607866367492853805212745272658890697656716399505733508232026847424484963260204826803931814641786725949524271788387181696290022644021753017864677815274676539261370608315266735520959534553478275863707304069586094266245135201644707655220049663002526834727775047735746213820962879972163028917502241487594564397495945840679742607612665027607640546844360626570174546422485994446808160378449567796113115794845080046319308126486316540121303363674353380081138138243612007190904649906190631559992416678811251665429165371512457658916331260062735110390897040505941556299323807698055052167627276628101887289404715123256836391249129301443850012486493420723535705727659323487538551303063567119072633691997276413374729226655922547589389527584664938888665369563677987498676055170229315874894004957421079273062545569639184509362899645919181016926176574163833381114061979968132980066573427555750066807349317233718527478137955206458816359841446996646378275860005259452892567292154923212956704077573308655517410732786773405619795899035030843452231974900495284062759258995132183739712000681803614103606824797121612367595749756468928657460187526608557108472445139633369709371496678730889395031662241590885864765900849941046252487967785508126273639944819461378043401273314211988516354137377194442188644942963504539685554874242185979491108834109291928172938508431174433030141753110574049874276759936412692384509650080300404750683619230566535357627582521416508661161360610624872807424509587144545879400650252928005784085860832885721355986173955396377956977357505623822170038865064)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1663990909469398235086463440918,11107083394542581475485917338986481749727647854,33945143970446965905524,2436488466673497512512098408622,31436548886215157979320,252573441568105699873661650736127023301,160191122354913103394281832454032726217,3783299521305122723869572929741,22716853391916786698027702912456929,696981373615767788967370575634326090684679,502895776268746819076542077066179230188908804988672271,17039081617351970857725680492471241819757156624,297423793973223808626891025,72450228210301701258760147431847205141,33748837860482896358188916876279030563435303153070324069636386,502896873064084296795560364007159652676395892986550574,9220256516530134106009404528116701811239278726931943790945,2337507665930563710560560650595,140910500516138316243015288225541134692,769327164374579961633781013224635651625193742439553384,2387036154918914045417848609129,2387033736033464457321937738090,37635303532075701672301,31436512846421143689582,769333376514938183281015561501922903747653629428111727,37339507038180726315376,299841940490078469628369265,259946208121448173377919346,20203587747835236895483439221053811,168167463518815839680046070504663292276,425564321925098646422985077,1257880076069948437562737531254,10385802025136883935279261779663223,10304672454427731124352693495110008,1399406600569848070265815528556756437571961,30994017786378045936772819428776314,20203696703488673520364641367890299,257528356446190115056687484,11062421999159169200296371972394019907391723901,680645826567266807663659115866879775742334,2466261898843615275038140537216,2684057110611970326403060210049,5149866562522605894808111790424899906361980267050694430933164512975260,4468072241212070306,6302292201000039277504010415598812352495753615638227327398,301058835699517911549024679,20203181662395035455989523181869481,2476177510334555939558418127274,264781763735840319162915245,51628966284663177953067432624903488253831680175227410807265751,33060024428309432408539,422945697007493948034235064534778631647341015647708295227008883192,227993175559886864731752807217707928700872144193670743274561705996139167422975]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 196102200006234122576618123049053354509622475687427316994212563164659772831797754592273632839833328491297918990607262880447106938032282919925842721441898739920590222438299490003678896108600330904159510911702942778343498548307599011004056903983690567386695384748318781131315062578293072741805665955057879555095077425669178004344928511189156538572294964249073681288198787425423558547088317774861951758750263355711455744194198193856711558890594667510067013869930399684054899857560648573416595796392768928111358668419520842540165004825523120546220112153693950973118220402309548360980172384145728779809865574161584365581699341935177762419011140330697535560012911247498689826055955537100681912562593400507182666494570332967587986457967200112258387636672702515945070594094369150234521077892657020938848451661409767744722938770394793387074471138996138270950599651488931342431747158160588217640670000503587900138835207228434573110670146844425601558851836330957055544189675630476467789652232856628223355777566369991641981606474050133106524850053352738601881189256229998991983855418565355253622450799729714069785611581296503599327061192311099351483797261783003568594771183891650230676778340187474372112080615550908929241826541504727965730361321465524419774806022217144374927083278334597535826664747520266470090200303279559174161374392114786652146811408425848406404813647043789478555023584829895101805069828650151173982448071837559353202855225051862251490046411763045325607897175271411400548314420731801965206226708791107102302018429488459714806908492920346635204063904571635720116952319124356554554675292223085298811326396835582388432922972626974106174765716894860220377574152566586616442458223765754480400766398907205440758675171728913613383403599205685051948718228006554477004869665945879192421711477079512826847897219099239155427909184056847887400912015695479808388246873684133961821833915632643594401760579144983750062259613795622031148859286237814357174895061891760048371633994761746802930253892002261218957444196097193699115103717225654887405394334294460046746480249617973276366157284655456957282683442662348041754295244395318949139065542726105496505741845887151570812920319540773855668705851583952232549137717727431611604075239394010584039151649602089320649987199372595607266683942594605026059220218687344374174280508857691150690581879015105486537029901038896160767627830707789607909797969615573483901363660101886164341275003185687831228258587392807603808094279907188672623053542796238369905519436148954279532762442395825034434851373278155348409939780899809948986507754074043971362585400470630085251412015082896815035497323365219010768095716698672159859976501638543093078370528700619785858749879471948057556133189052092440136997213011961605345518724608196247381421456752805859074252565282599966052881221693733069880796651094020830245957002973195922025892320783963178384637386163853272634112005309340385850558794611331949485699761174111495196284636853879157538493189857131960756676451535045592844556521671617004269989841395129366000696470015484377691578662951811674326846590989579570064275029988638381629319574408945258596918066721636489078480875840144409544)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3109852884902137712962876283423,93911471977830518446922457449872677422025145588257,291384920349360462299765283,276871759909884330202274341,1312281021790073966051390261117092745189938,276870726603950640061487957,6302331123711912299393110135745426482625249833547197586299,90989450219106941139921713006793126234778898799487,229721881895267356502236032,301049538378357577257622401,754357002568050955890390266808908291249559867724405669,6302292201000039277500686615373272430875859061720533441447,2525695110135119783458046679976,24339961226687048228242968230927273,301050276302181319259102124,28383337896204389814947250991471869487866794429816852702254735972348730367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1799506303027352477911299375114022502409754566016418167648200603099059778044330184622031464929122785192549692568500686777320957737870426454176400892861951990235154166494638731778251508793065408354632392458710123268071980251253523420373633250617335110553171340465341790442115379622932320154120889164883032884476080731983492135668935786498935422279025598390016460145893795195805537261569505802959692541107007342944698464073593134731074169442035597146495900409516088794999886754147882676702557207443696378070398235673607705331815923552226785209205407250097410173673880574118363231899253792823018499331309187138100871513595961155998264780616127925323610696331845711713306733594788273028604896794382415402689494368807779991782107068913839406671512662326830511044558620521140726649058877498336142552950744943315895156767763968047309593446923914656643112422958578066888818839292550567218829670492387271920144949908296664372008958585236465280034008517525844988721493355106684867351712956959147822312023874966281792262365790567586622512322489430879904560802311479770927933791642981412787319350329028585336781324590783812151954504439193220916377327899296615878981346089428101164011205478328994316092602516723455760891563663587048640470472005659119932903817221362441852027204756436663232412782484954092635957908107131706562712353536086795652740764023352467384277980025173933134246434292375347298528176523043619627861905350951986193166127402597678662198611598430658548301305158342312994241807333795337905386122799190396360357054848716227271256423446313603509582063635977514480559840238847960587202613489887498066648591177469388709748429779323130985940548002005249009857368293239735297934557999538129590017118005493358557752615703026013538469934212068817107908023263048984864862686094792249673624897893110771337610593932970183431965594737442900648322018420765506023635680395938384021295585382691033258759416583972472315134090692569109145216783206305842751061359307415005293347350243820263206582352711686597218282308671196412358572609011663266866942870958726363453146343772270678847718584951648785258536036609149771145449954572471893904543967089325855889077950895599340634827949866030848104345302965174171721293848896057747852141517231820895516148208486093693570539316633878828793472220919491048004888818977901106929468949628550726958875551467632668778730267738028989864345194891087457000657711769114444315128015673327162136729788219517438797781216116937485358875816867782445647250386350714320827366579449858176844590827862154669391522533526121386449396501081836898676606900911320893255433785845052818750770198276588612184928679598248447180393913593948118459990628338166660215739208250580087724068468369715629992602860325601386469277412519836562618839093640325222713758532916688665623603910848205422642731378034979336400279323434670179171979404222903340266278721453256030251864496190007864815425999077705)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93911471977830518446872928967672927005308049693710,10750233357081648259455455365674401194078116881,307104350853815922052733971,5709671416650001182430174320750046927195118612,2139382854588404916955612617750,618743462390627966974150782576576597837231607112241242645133990936,297423793991242609478179867,696981373615817341632513648589788972850208,2456354751309061566943063710759,425574947808184233476791340,114733454310287781233566183637665365503833002548271,203122855550841327644318789,1339477687708929922118978137682629318712394,6302385000508270865798287851226868753504259383081919847644,379619974628471217819819229,6302385000508270865798287851226868753504998105364351426038,404842535946043484620952149593732591254354672938823398304454548986,1328622551013761495000039131112186009886204,6081672720839127732653302577950269500585711252887069531647]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3506869635531534496035912350252577628504619188802123757520177551563548997862008915966140849552926509292397735861612476683864304023775357854892943028698773419794146422246509002915661704236508618245516583722937803434364106658738473563661914365079411908099568549781678124843068786400040802015032743157811360722338042433429184508749132543575356539279329068897376907759368738726111519859716495919114560315216176262214473839947597085369576736457437349633902425554254799969827978146911664083323823360933605336946998565949599370752781734187352515461400622236206697995718703558220840874960567810893392738234450143374721314235683492243083778052097136078015440263031440368309284406820830895483219490763578212125748533932023421801674228050234160312612667895202716071110978578916280648366115607916272810598097314629484215624548817090410704677554121011591487953930079918796128249107024158023589530227525938526835732930872978603465984024439553043168358144437236437587082151596913773471878809451658493817343361870532295542813820126728026079755438610738024477126468712352958650919409388316855781546039349206786811129832910392841147094227578374753489884659984981974276348807239057127566899840121359986028067485840277987158351600652423914029349744102852659604067883143400366798982571937560267395094085054428070718004198132272087711349611125107486594929856736042327295487826866133683350953843646662468904455208965619577758853692108785129541359608400502240812235614718558937969441181479154587953323667662670707841161663459896064231698581225233529763194648682286708729317973634356046149491351706051169992194011518025534846461710626963916824554619046173311893259768934129966582726459276094041566499030443873043669872630439514837450272641289238959625761752108965605845836132561912089617966767765831969269469682609219522202103911341889809730194500222548789441214755818003887778425694879108588390763598335022427793574427337065939626800789896949507286892645055623364868067319165549876068081152064694720595346049839287188261348259842403492300207524676598451263983284055593861234628906446552787802074481305660679764032457848625604463061751595334220860005619667469425379534645449877262414957126050414811604956064051392841269682614535020280696370561997642761941409819053923860634651355887570432825450471216830834954933654728353851010180868859694659735593427552398712825049135078124364938815102280055573331073935279049403732212271879075494651166051014276458878846135912550939753906546026865582538883019485114315932487487450604985602214107119491756296085467027322333392537404158886808923911040431544128093665873684801408915054846580148985128617739177301090698958349973802954303437070097327783657989662309192891762200526354735239081929175530759541603569006499531384879347281238354235436888462106549300077860627454838510871461044808437834208872464728698202085198856523562144555552972731231952373852424935833161542111233945719306448688127700460)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37192095226146978176538,85080734143383199721626390246577938076,2047347418577496177410013833326671870893863,51629137975059088218656214566470155141244281280160960152346487,8578361954808348182894999220332156330523694480954751519994430888197645614447455858534948455849983]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3392861402296308178050361914083534436493219544920440287226380352177925924401899375399578406732573522770238412698545792625638840653305003274751864705834304346131845077742432590694646736468467035352128782141102299102077760387594542188648546913639332820492287589924064964415433118841118406458417971318164937839436338222448356946831628697690623625407776216990076355416422748488888411888894949439508248290211577911605672538489476041075840917347932655195153062547084656856882271197406693082500518872133050779348286755333076605030879479016902181070162595407770814815700220369338538622828232988029573865029045651577209326949734876777595026096052748846415864408313371968238377546609761360142222111684186744926877037111130976857478113448690652824320376165959489307237029494519388179408054389908508823321556742417578095223918469863710770327309059433989865010302247700996478400809070263386512614614383890383979052499647952706852319536791677280511573768629278778730290420723707620749451727405168855548972867419751176267057287009819422204545388679699241404648259216496660305391311682934511766835273759470599586450405668492792699605776697041320306965732353163251269415241717475154874598407279680397490051884690837233631582273275809097438797231804842376705103725384489636069497823330388685870293034672240031720668973814543486957964406392829663437533099387560867879824707806558725076233920051181371844430154724482871200375351933942048334996772754168383183391687713271373036084221225994578542069928922410920041072036366674713585385470136212811745291498362745807525265281787215292739405469176445993204288065422787796592141751250224266366916268421968773786644725888397976218940902898006081614051741918111833555870383120435505194616342134248093536471988647359554757981893735889752744951728448877889329579323975593140034498646176078549852373252927001008948326673486144760293803501923242930998657741892244782305581513170938200402964901469744925301138875467806971099215850002370238745520720337870534700827143253296407575974064885402518963398878208171346694587223429497064648604254894250129493490509879748171950752810963455268289493286276297222742010867234260904909041450469394843338866349228861951737726419904820787356767200228159732937979750678587754984837257669932054820313898935798615386243634532163877332155334338077565179464648934462062628251864960714953374238507430446809298879561982116008110186476953368926408947802641132341787201230289268635544108485627945419424170442464458163638339751692057881819890975931039979819177013633283505162780230932352976492179828688804808488825564748350478821076160950648934401423891908414747799569424408168065581179380047283551089592190604071590277577744817590780981960356381951978627096915256791693969451236579366242088696022896875424258589268475418672778016335055150886575015274)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [232137076788919857973075981,769334106507357283422642559964217377136750412973744142,9318075785337579123797209337041784424810804668256063070229,279289906697023172663287834,3109856503562993133414639050787,83086648750900355681845256570205642791,30992789678531565876365894257451048,257528208872182545231224874,10304702164988673973479291074093099,85080734143383199721572292067951681580,696982703574049205384822085774369082187827,85080734083956028926662957472991420468,212686865177167964631703080961911332919,93911471977830518446872928967672926994310785933368,276870726603950612681072697,218840368746951182229184570,19148337890964675408824519141630012,218840368747017152926851133,291386101679556090804838462,291377246269623190708035647,228513693819347853506781249,247854588273604686532321346,769333376514938183281015561495876650525322120644534339,276868808088519353312747589,1822466578196682600645664186444,160191121948815571131587991878788980814,168167463518815838940176698324464967762,14848516570173650633046878514847827,17282405734701699701986784781279316,156867484051891632757474265091821281365,19554510991376063661379645848428631,3169277630613869799247730155610,275668146175924032565715036,20852832871399801743476239965888605,3109777922941762106782305296478,13630888574881387629948059094622305,13630789516704225927292148277977186,473923715550627485418004579,479968344648700631291535460,484804047999225539195052134,470296938163849989098578024,475132641442308505797402729,3921997160081160453030136782954,9612937585881814501907884798376034389366322904086359187564,13630829135621776633729820454428781,111665456209411159274407334344532435055,7493731025885743187018365816268010958565417073,111664239264854285348659116995899564146,9219996070722162231417757013091096249777441489636035928180,939912169566206111239636746503237462278110449259847797,210377886208024209373012086,232139438260286119052845175,152215023827184312238058231641702211704,111663752338455275187744868016048709753,3109834742898240070094595465343,10385792149422749001145461331370116,111664239245047244425017193807754829958,422939670891748262936169572823819330451852810597131019377282654348,4576211425201856655,1742414548765372492122361965492033324851350,2139382857244862179753859850391,270824178864266266725851299,91354602522973064039843905517924478998229560860838,3783299521305050683868794790055,19797889998264751588655474400469249,19797493857452180266993867310768386,769331915013300852378097357819508039103953391798460719,85080734083975371739830841334800851248,37487819605291030192436,2387027691404276312182170591541,302267762221753456221331766,276871169560024179972153656,276868808088481972064887097,7493741923562439789122951066445182179172360507,9367750259541921376572719437293960801109876766927758500173,85080409377202842645930999019253571918,13381971624003563297959823989270695592199364947,61388733767028825563001992260653201741798894969194,34387865828215995048299,10304662511008142319449672326226284,13630888582135385269493603172098413,3783299521305122719464814518639,218840368692960791444595060,33945864616756353704314,203120789515474282090865035,276870726603950640061489549,36454369571818324631951,90258610044997578042521661245920019347222501269904,618761341930484064172029698266316927473669577841739709759517630866,28383310908281733998124888170159076450966507830161150165022905665003463161,84415795418963152478354731942804234747,277153449228913363789198435318715556351]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4082429103060479250031107896988739074751406599261943869922895663513139391215901452984042486688018565736911254843175785024813266932041580247267004138145689612454717420572750863724319036727534823921296291982352913829652382390362327781414871366684027660478603028235577947213869710579813026421481036426717262440249928213536460437082723430117434532478217259869634327976890678168339734537347505991497873822470887465847663540296660457947042393627440902242559613365690942853320831087858774415135648723747295993014091685318750293024240497064646020241746723569231589277569244885829096320461297533066157540315311499529062354168817899971344305256662900985220785239335008907954061991663773320335981046352836845998554970330488416993652119584052000411397370365545999500169302791608319861830208805808194777330036651161455862352890792898124411068090237645445473390955399429534351115000247071687861657933405940577253040096968989994097446280521107996543527712981053616589105867698442574179354709110280931343628506665714038455880949444383551271673751056969438337234341572732640187301976461013287760803427521448244809733144667273863832726924378404959545364597621786096481602527378124143533719305503742277506334681891205928953739768646610113262095372344724874563202313020720225918760581925918846948009253604995823099843166964675623454250918562927497280115866477521303569952412500618379899869122903042075265679016588457889912304275185731843509338959302589766163917511626392340582039944239541228420389459244171069924545646355208681813347593793122551383099021923139565525452660061480611313653677338787157715830271715035209384217535038485958669104840472483906962822287242323390727155543329525519545858214208254848448578020390590087913040596947843764532621532488382457030729289725592889454130351593026684560712210507689500482358198125530182575183196078536868805762721466794344929032505489029714930243282343996064035411070846575462847832359428744052452715380138865509107652685070630898063691685011623840362495920558456439522556522087559803216200088358822941858396793292661943209432096895081548566761342496563087766441264407978485184919454649851824708808267335397787098972145169712304663335357245888797924600952021460275153744166208258358034340417601601612010224158520872228197307454179458018845138266499271431803791911519836841974876263382013097544429785586130396933653789609195557908144736712546000021664748288853020482935355872104477880031096492753876418912130468479539542550611981001899312785856649215775943574686620846519092093638714442597783629445983525157002354573088609381565478875677508781079047547416203093441365014143969090568926183068982409370021174158583870209496549861577694879186607136694870450944725038339774387433210478552937160647942597341758310562564019953100596168568212203749303434725690199806509284701268279695838469916698454670842506449690224006985835731630095404588422071808323435908645568535958645584788190475061648587454238675291798889699120572039893731439918756917965262025128013216826617201661984618885166155850095834610681314667876984753516809041197038203684130295454756386982848133738566598366112543565795210209875763403150993809442611582333043306225835904544679626518129143899106063835378443563293837209123073502801503250145153894868898773712895169618948083509468742758617502857586835868119921)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2990990087325772395229620806215,769331183504082621616806023829443421653098671344198222,218840368746979769531507285,232513542619166801661453535521961697396764571268174038278263702391794571682415,5709682305021128614982271691762444252172264050,17282435451309190182627788065088117,301056475002731203686310519,51628377710592321761340079901947721101774218356228371130884733,253228319048638126180440218127293555331,20528155833606477321803831685948052,297423793991242603572077210,7493731031867512596583440722356800852923261602,769331914254901287068265195007382312891129249215554227,2268133457181772466007695434423,25962128094038380723412692422664888,25680714168521618989754,3763492480381408793662777598659,310731571484824760218821317,14848516570172617543277176276918991,132938216032259358608152706859912143573,5709682305021128614982271691726413256130044630,19311191453972049745193017638396631,286549216710475402313999064,214005698540157809305330393,301056917940662783750447834,93912765595280593014060465009065918277541780792027,310731571556882354256749276,310731276336919580865995485,310731571484824760218821343,156864157558443595196343363675696145120,156864157607961197801100501972566680290,310731571556882354256749283,2287990063621260711210505216740,91353933457041025680597942974037526602861004464870,154209028436700308670416664186380886759,310731571556882354256749288,301056917670446806108218092,152211859682143577202560456828615140077,252573766324358365350327731258912547576,93912854798261387136553031152234967556043627045699,297422760919493896913396556,628659079673799080498073293021325624758970891102920375375108219736,2466197818395379167677513999196,18580796868032011297984188744213341,132938216032259360084288597902396498785,769331914254901287068265254428504197850660160867869579,11463938844615532834247895800537672792044479373,914780033997013858675504494119135317304291,6302367043404455670688664800705776480075696789502735688693,3464762926380856248085550018575842009201652606488310100327401337922555,422944693210810376341044873245503046594111574130991430984283726847]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 229922724434069177274007456761644135300542685720473142805627295729370119065152404050385700343909275010532064249303314844207571139398736940079824747225064092212603105678806675211436752493152610123500071866901878245037600700902929876614319002867893604787116526052446306944632444492084547406335430809391248167888722859305223772900890889127352765990441462457223404804360819570111123249639750160370846369644714335977668530730075791837645722932055101546218050699079706138222771116383639446509334018622138573162559594930073443224014209522210791002833681042506272900294857702182610764976051783713152910316742055785781895246645804031687860592762728483755454939520938522412884774959517530989989848019865605819338598359872797681770827083743386436455953690278099685941957893567134103013576962169292905411571121488580441160870111888798767491472051030733330404723376475823195184095045046906948881902291692495982155392858145736775364321603616745654676552809460120189870192333295505354377008908963480557897891478076972886263869646851358770795316474005304997740879303467529785093471651470759397479824094002489277138467377575306417186088647993763172540721969710574388149783363111751426350426110855661079732118612824377263549663092820930434901733707729892249657571528218648111404459013056991785423738136228467044562096745101061095579845201213328131619836484573357087132007368865667817784517891665066553883961140768670642887011072427539619051310112399084475098657624366510726284365116289636850125193057630995604809086433848466440032796501392029139079004620239904528430891047039756741491867935417349483167786952239235410839773429653276660566626925660330446331629904338923813639978962972811853378734761499881453897408913536473518269794771988279614628454077197155060085189050745243340185200596552248687618175526674744131949079192720342982388190130684301734665840799244484817842935880457837351245483473352873930239363112112530316827853359541544328139265687837211460488346821520991350989273270155613893755573887366845350584966639240015251811144669420685811753666034377862371257798935004488620068028406227893489289988710928389878397168415838351348499375912082989109051638936518739830611527208895525302691983050452798267901953306523821542047857152595551918588644273211296625168261139674283850990916453384858370373985700983463309711596359899420747334850017425067673840798807853768968314645372697288123551859437771688913680352903858383815536577662041132869967225414987420338108602472327961539881683462148993701955383651876444155430757665033445816763607374840057646825515004683616426021620736642497604202986894457353272619043984639515833903546460067116455444352649898906923209934780996872603290206915160037615980168072396649561653916742221158687874773237270948355739118446782889702832273929373912555976231796081663784287688012640453004106103547353366058973746158774228925710221396354201955550179095437189768694315965194641627137207376017155002026879988421670383229591454313278558531945822966529985642733227880945546280197643018664065230158663311541351758491582882026186859057418114615231045964045045727962698309111771464007876605176284167852588610397025359017691038)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93912587189319004769075348440979516339191914177674,163511271291118902777154615176695391373,224884996043430544452592784,696982703330798934585419044165379387532435,7493747369409538985392363754530598204315280562,11463802731668764458846792791059698671781422288,2109704937004138858123457996000,146231712974280682626734604907994948833,49820572470663334015588708566979645410674639238263547411703016,33502422112677936669930,769333010381129285245453778433061595571427065757705452,769333741131947954020226407226374403117070285918184766,769322778442387607116783053910223151119056143417353535,93911471977830518446872926545394069281922291606848,11463802731668764458846792790915451539088680257,6302292201000039277504675029527323335140781688696754939202,6302292201000039277505339643525215793077161528035787417033,232516635100351708157742078675162730453418634128075818687611928873546208781799,8207670700138946793144844486970154631449290229,4716002118546775899570215766256811495842735751723463985961659427415345044394315942755398824183980521916704255]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 104914548839741400418192972820444725479561918447448733602599059604408712613312436144638697618201674134105055421722566856658849831637398536218760089562235054359299998175763527679073238573760680699670929972912208924191464918430159446338090459697188324309128730513294991080019826085479564255664049267186165972325898797600924259489578519876973654358782615567119931758519640214147521221522730722143452459388365132122904253003503865527245010502050666979316728894955438881897168872488418621192926722769683792351002270211312384441810386198682425642580562537813956924698669348925629125253312676331420915157223769441935546907986547596113993968719037667162277830239336233764291564408354416446106364110199310361400055742261263699508639252469216691479473829259557006083006191841168401852111392851530414718364640110134968932737194414889448430074475522260180565957350298792996998784721676664155869206094353160146515110217396296721422780042712442795647185085051963052746251916185013207973653714505676046626181018811024735937824598901786140555386641071128207891002244207053926046123725355362539264282762796448434198632349766933355450477499291975225431422246735175567693009141043988008216482727820407079919231181409586019345461129579747338957679748901966874667739032684259159061895904287474947066986567730017310877651151223905922648138455974775530880935979935716660114129909232634362537705523254880936663383840938285546445245222734750513870089590269700045413378748474143008093998146439669178279449746113092840050579003597079652171214066900831467270154475167299014599293173333907056253200112001126439908730157835543028637040865929678902874686096655895671038176028485497109963822034389562282837549254071230439657467982350875565962260523521062986350149107290167959946552233810655555473891602335894893759149166420475653591087897057737580330988527035078341553757888364009610477189405937047223777988353133431367672506478132186833839594813469804733272355788340199957346500703216976231890554199485513476296159262973266025367741484899266010819578335921691955556505623856608354074083863160937545753255727245593588512269830261614867395621906038014721316528755997031921766886174429375974520548195542777335918237088957826264021645808900732093511619089510065685725793635950831961736649151119856748589448740741410102806270623879089093348249329914989729056385182717025340332497172467032261057007901416111062168951462268702154277079209660023621696298461322169167614944675383071978353959201838102107257447059764770786052079058697969274434202782066579806724598072416396593831165800208007675847856486701350963863449034182601467616349477253623573792311336127388880400759639928883238926029787826496438035401053814541633591274599784691304140305081786158751260580572460232967308158849604219587254693170170177305434709466339622562868480580578847995841014155070310352177020540026216158677640882093940500220678239056917176090903112)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769322778442387607116783014241727391711070904435091132,6302364048420798089974051428337526036797964043482748430120,6302364048422046964374271426690741681575167735310151067628,422944491803960753791528380833308699770327791747045650587704371199]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 666079672912845224928089830082334150288085627536860765012353329148195920048666012354007889469954618644069292202696158176391671236203505745160320650058195147450190104063219580214898918355845343427108170254919012121155714369206953071743421237939428896978252238387869596483497804503110856393610733582129855059209996895431398753506824475747063642062565315605436893825795816579145513031602416935594450884410535032235605079120774208200895004084792972627801069762153068239652211326890616894819010003945412234673112223596316325260448075226176444235285324336425781040067393685266066586108333343771090695608960316769958713537207162188901952258754976453119260056986985210890427596610915864275775017154069141408057702680909183219958584462718968142251512731473040972263919430042220827980243424991757951218537391728180313040062386923921957172986350801175764281147501661394810257098938175188969007340457275973592646086011657138742436786143073412736141796009614788562225872408636162913640262978256578571287271874822429667623758803133322863787207829073663725706019835589160845419324249877991911855131297337335597090308241743842975409669244884394294175715479311539839188202919483354896843175041079850161653995005565631846104104621861639076195611317311740426572092955020567673198900274671940094588876617471466969816114554872658092532358487697585161673892637099845856196580244402883972894946170316879852878544078702182134312772950527190617738020481543035832718491193448564580035662951388053015631894213267657230550799524440147752536912845410260891605693047826996205847324757193303909663113050180964556601199620140602588065293814518497480775226649955134901350618627835465104022271674461321689169749532782446495470004789729292493708545358173858352318871428567681097306701988851364622169451740289875781459422301230060321736709458306029569257000403348687227263942813906998292177406654926122889152565209666509812244583052132486952351538262306453115465902988699210415420211546433200924059169327301936749399572219533344149695644497107229577618132831380723638727186083212114330498307667805445178357062609162113124296732555114030913945114345030857719703048326016146410168332729999787677486429884022603049025093965085265736841536809894989449753060516967952999848625589874590275506867326047390185403078825239686715813582840198615814946077208644254608161878008667823165978666349927078773742030632852209339945827541996951385705541090250599103336262564008686103760854615632263586895201637794293436260549690160446223677830964160907014887452159255614181309255941002521787673617677127576005172428799973125401256936904156064084459019037678023987557430990153036835233584616466903992513602298199686762165610432640089634871444518616750342162891563794864411135057449307653120071298220001164235344485133741403118638353395458524447684419173041752710031906716)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1399389981893159723980321385609796330465287]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 8 s12 10240 (Replay.Compact.unpack 8 10240 1329137161760513988374491334826500787666948)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520680051600698962416574705531296397493064266602762314186752 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10247
  rw [show get s13 10247 = 231584178501592337520680051600698962416574705531296397493064266602762314186752 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520680051600698962416574705531296397493064266602762314186752 : Nat).testBit i → i=40 ∨ i=52 ∨ i=112 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520680051600698962416574705531296397493064266602762314186752 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520680051600698962416574705531296397493064266602762314186752 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520680051600698962416574705531296397493064266602762314186752 : Nat).testBit i.val → i.val=40 ∨ i.val=52 ∨ i.val=112 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
