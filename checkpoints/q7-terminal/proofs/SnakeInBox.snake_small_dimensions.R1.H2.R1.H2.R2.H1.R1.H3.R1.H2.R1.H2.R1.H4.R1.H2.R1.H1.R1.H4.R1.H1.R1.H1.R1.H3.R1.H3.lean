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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927)))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582)) (.fork (leaf 18143082831885) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 88520417992841) (leaf 97316511015049))))) (.fork (.fork (.fork (leaf 114908697059465) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 14844950634499) (leaf 83023128322179)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 46731190509587) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 86321931657363) (leaf 99516071190675)))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (.fork (leaf 118207768879251) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782145171)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 31338296188951) (leaf 48932092846103)))) (.fork (.fork (leaf 31338296188949) (leaf 48932092911641)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029)))) (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 120407194820755) (.fork (leaf 8043618172539877081226) (leaf 1286173)))) (.fork (.fork (leaf 18143888236557) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 103914654638235) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 103914654638229)) (.fork (leaf 121506840682645) (.fork (leaf 103914654638221) (leaf 103914386137229))))) (.fork (.fork (.fork (leaf 121506572181645) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 52229017165839)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)) (.fork (leaf 105014032031895) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 53328528793625)))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 88521357631641) (leaf 88521357631633)))) (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 8265006124671624741008) (.fork (leaf 21442960056323) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 94019452690563) (.fork (leaf 124805778268291) (leaf 98417767637123)))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 55528357404707) (leaf 55528357404677)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 8412526040113556504708) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 127004935774371)))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005338427555))))) (.fork (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 97318121824421) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 128104984289447) (.fork (leaf 128105521160359) (leaf 128104447402121)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318121808009) (leaf 101716168319113)) (.fork (leaf 128104447385737) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))) (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291)))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (.fork (leaf 129204361732267) (leaf 129204227498147)))))) (.fork (.fork (.fork (.fork (leaf 129204361715875) (leaf 6862972516324592599178)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 1417261) (leaf 59926672416811)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915728511147) (.fork (leaf 130304007577771) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 130304007577765) (.fork (leaf 130303739076749) (leaf 6936768500368374268044)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (.fork (leaf 61026184060967) (leaf 61026184060943))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015240155307) (leaf 131403384971431)) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 131403384938639)))))) (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318524493969)))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030833297)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427))))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 103915996995733)) (.fork (leaf 99517816152213) (.fork (leaf 103916265447573) (leaf 101716973625493)))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))))) (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 135802505339063) (.fork (leaf 105015642742935) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (leaf 1515577) (leaf 66524816023577)) (.fork (leaf 94298575369917379513745432) (.fork (leaf 94300641436780481776877608) (leaf 101717107974313)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136901614182553))))) (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (leaf 1548349) (leaf 35738222026797)) (.fork (leaf 68723839311931) (.fork (leaf 33539064438813) (leaf 68723570860077)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570745373) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 9298023808194401697964) (.fork (leaf 1564735) (leaf 35738356244535))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 34638576082975) (leaf 69823216705583)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (.fork (leaf 35738356228145) (leaf 35737953509409))))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469)))))) (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 4899528711) (leaf 6912925767)) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 114912455614661) (leaf 119310502125765)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 7181279307) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (.fork (leaf 51132727140427) (leaf 44535388921869)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 59928551710733))))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 53331750395977))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 8265082710607389065360)))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076869) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 117112149942421) (leaf 119311307415701)))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 9298167940976811344076) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658223678075989245982) (leaf 122610245099679)))))) (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371954918370892693662) (leaf 53332690051161)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800609))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 1859683)))) (.fork (.fork (leaf 63229100073059) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 59930430971941))) (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132901)) (.fork (leaf 128108474179749) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))))) (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 65428391780423)) (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 135805324288199)))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (.fork (leaf 66527500738633) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 108807751488355205487591464) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136905372803303)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 61030211084363)))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 138004616011979)))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 139104127639725)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (leaf 69826438324327) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (.fork (leaf 9372022478413690945710) (leaf 141303419363565))))) (.fork (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (.fork (leaf 141303419347177) (leaf 132507057856721)))) (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 141303419314385) (.fork (leaf 8892402629997261095088) (leaf 114)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))))) (.fork (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693))))) (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 140204444672243)))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956300009) (leaf 141303956299993)) (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 2056315)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 9372081034554964132026) (leaf 2072701)))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768189) (.fork (leaf 141304224719069) (leaf 141304224653501)))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)))) (.fork (.fork (leaf 141304358985951) (leaf 141304358985919)) (.fork (leaf 141304358953199) (.fork (leaf 141304358953151) (leaf 141304358887615)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304359002361) (leaf 141304359002353)))) (.fork (.fork (leaf 141304358969585) (leaf 141304224751857)) (.fork (leaf 9482770506747171700928) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)))))) (.fork (.fork (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443))))) (.fork (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178765) (.fork (leaf 3244301) (leaf 3244303)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3195163))))) (.fork (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3326235) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (.fork (leaf 3178789) (leaf 3309863)))))) (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3195179)) (.fork (leaf 3326251) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3408175) (.fork (leaf 3457327) (leaf 3359031))))) (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3178809) (.fork (leaf 3277113) (leaf 3326265)))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3522875)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515)))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3424599)))) (.fork (.fork (leaf 3539291) (leaf 3178845)) (.fork (leaf 3277149) (.fork (leaf 3211615) (leaf 3244383))))) (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3178857)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309929) (leaf 3178861)) (.fork (leaf 3309933) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))))) (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559))))) (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 1138695) (leaf 1105931)))) (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12482723847))))) (.fork (.fork (.fork (leaf 12483354682) (leaf 12885426183)) (.fork (leaf 12886007872) (.fork (leaf 647175) (leaf 1105999)))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))) (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319)))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283)))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 102264245534736) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 94568200896536)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (leaf 105563317338136))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 94568603549726)))) (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 102265185058846) (.fork (leaf 105563719991326) (leaf 10603847710)))))) (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166)))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 102266124582956) (leaf 105564659515436)) (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036)))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 138550008840236)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 105564793733166))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266661453876)))) (.fork (.fork (leaf 105565196386356) (leaf 12080242740)) (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916)))))) (.fork (.fork (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (leaf 105565599039546) (leaf 12482895930)) (.fork (leaf 13893058618) (.fork (leaf 116560715481146) (leaf 123157785346106))))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 3] (by decide)),⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 45] (by decide)),⟨(m.upC 13 1 [15, 5, 29] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 25 1 [24, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [24, 17, 9] (by decide)),⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 30, 58] (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)),⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [30, 27, 23] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 29] (by decide)),⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 5 2 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),⟨(m.bitC 27 3 (by decide)),(m.bitC 27 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 42 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81366276542478,46182978195471,81367350284304,151736094461969,81369497767954,310099059052563,327691245096980,362875617185813,433244361363478,362876690927639,362878838411288,433247582588953,433251877556250,59379802542109,332092513292318,340888606314527,393665164447776,464033908625441,340889143185442,464034445496355,393666775060516,464035519238181,85771840229414,367281180872743,376077273894952,393669459939369,376077810765866,499223113076779,393671070552108,499224186818605,19596021806,27651706927,23354118192,27649085489,55572729907,57720213556,62015180853,53959954486,57720410167,62015377464,62015639609,57718050874,62013018171,178140481753149,230917039886398,160547220000831,230919187501120,230921334984769,230917037920322,459649822396483,477242008440900,512426380529733,442056560644166,477244156055623,459649820430408,512430675628105,477242006474826,512426378563659,28725121100,28725579853,398961164933269543421546575,55572861008,58794086481,63089053778,55033827411,63089119316,63089512533,63086891094,34536232497912903700568,178141555495001,204530908565594,178141553659995,169343313154140,239718501879901,239714204815454,459650896138335,486040249208928,459650894303329,486039175204962,521223547293795,450852653797476,521227842523237,486039173369958,521223545458791,21745864809,25503961195,29798928493,21206896751,56109797489,59867893875,64162861173,55570829431,32174977212080062009464,208931102888057,477245766996090,490440443531387,543217001664636,477245765030013,472846644777086,543218612277375,490439904563328,543216462696577,208932176760962,204533591281795,208931637792900,490441517404293,486042933760134,486042931925127,490440978436232,34536448719079703908489,244119770468490,230925091967115,261713567125644,244119231500429,525629111111822,543221297156239,512434432610448,525628574109841,543222907768978,525628572143763,543220758188180,244120844341397,239722258862230,244120305373335,525630184984728,521231601340569,552018464051354,521231599505563,525629647851676,525629646016669,516831405510814,552017925083295,31947657376,33021399201,31410196642,31409672355,31408623780,33021464741,31947067558,31946543271,31945494696,33020809385,33020285098,33019236523,26576785581,22281818286,66311590063,67385331888,65774129329,65773605042,65772556467,67385397428,66311000245,66310475958,66309427383,67384742072,67384217785,67383169210,60941766843,60940718268,56645750973,302267762492004626020765886,274910391472319,266113224184000,266113223659713,274909317206210,274909316681923,257312835670212,556419732115653,547622564827334,547622564303047,547622563254472,556418657849545,556418657325258,556418656276683,538822176313548,538822175264973,538817880297678,279308438048975,266113761120464,266113760596177,279307900653778,279307900129491,279307899080916,560817778692309,547623101763798,547623101239511,547623100190936,560817241297113,560817240772826,560817239724251,543220758712540,543216463745245,279309511921886,274910928015583,274910927491296,274910926442721,279308974002402,279308972953827,270508584964324,270504289997029,556420268658918,556420268134631,560818315170024,560818314645737,218839483159155665702949100,4107749085576597742,379611858025047785011482864,3723878398533908715133967536370,33946116849130403926261,35421892403824187412728,295012731564574974149791994,2505885644570463920013420826876,162181069680248262223061613017412342018,25962752021863252519119547878772996,305884946454854524398768390,27451673835331179581705,295005647204103767823323404,311907879299243541086212371,23909610725211147211028,2416152854,4026765592,6174249241,10469216538,36780085532,38390698270,40538181920,44833149218,3490025764,4026896678,7248122152,11543089450,37853958444,38390829358,41612054832,45907022130,129757137703219,129756063437108,129756062912821,402469848453430,398071264547127,398071264022840,402469311058233,402469310533946,31289353326164871090491,33650536567599693697340,33650680691583862575421,394124871286943072905269566,33945864629959086248255,191337842970944,186939257491777,472847183614274,481643276636483,468448598135108,481643813507397,472846644646214,481642737668423,235322603573576,508035851194697,516831944216906,503637265715531,516832481087820,508035312226637,25962752060549764190503219527389519,25962752060549764262585005237047633,2357267556681259372349974155602,110874169684,86178107733,26714110299565811962199,37635807919851809476953,379619974628471217820340571,3109852885197285618142229631324,379620269776376397173166429,257527913381994995692802399,2079954478262363281442927645024,276870726549865660946780514,111947911524,110876397925,20203726429766389912307142815322475,295012141304800008190693740,114094936429,461828554846805744978694511,473913975381508598435877232,2476177510334555939557612818801,494455678061052546466845043,115708039540,2297839181240535331792960917877,158197117715687752731464747466059223416,295012731600610359648588154,2060145022143449308805405741435,2139382855178826834701491671420,2436553755900015486631912182141,116241895806,116243075455,301056917940763964056211841,2416744296976998214624686018947,291385511383846930658562437,36750364204313750999431,461828554846805749273661833,295010370147117758516138379,278084965896596592349352333,19797493857452180284986300823703954,33650536567599694778771,3268312835528038054057002471829,102823137687,2416750342639168027681126224281,102286266778,113023685019,110874038686,2436495720376259463441191375263,297423793991242605182685600,308311653576219430940381602,28042366043830084112804,229723062631056051436032421,301057360662582140735721897,30550979072081988686252,102284431789,3773395991840173693419877044654,696981374102783336584288512231770890441135,30551231273664879989170,113021522355,110337495476,3119763651097492908273139454389,696979375635865440794415236090395668844982,83086161844304760700203810415336296889,478750269027835068952154554,484784271504135513069195708,102285480382,3819501137640591808,3773396000105323967912179667393,696981373615926277934134157719443315626434,232141651671449567822746051,305886569966464981196739012,295004909280271238586569159,301050571450086497807700424,308304126367774272855937481,2525627403204806843238224007626,113022505419,27747218134252147839437,3783299521305122794240196153806,2466236504464184582819367490005,470287788290532664729211351,1812554594516146522516192956890,105505984987,1938474340153056681989179226570437772317149,8600633083084023788327799076557279,470277161668759962972721632,67797605706495997883648211980384342500,301055294375075096216506855,2139382857244862184151906390504,680645826161727554313344698854611398824427,1992894264339822927009259099388007521128943,70456386216624323169345438786670367219,1881890119114936044387171766772,278084965914610986563867125,696981374102704108421036125896660724355575,27009186215327559356920,302266581756288517379789305,3723877189608053071708579172859,102823268860,461828407236833154376339966,696982703574227492932242776316835566326271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1639608724116680649445613350653464150276095915754967111565231653144968021885372446852269338568265102843604012573194328538702383868640556347961282525631405505282214494233222688529176238159534037045818544500162515357306622834515347521389771913833648755052386132033604684951090064724415473757090373093251598339183099471049182312333861980747290655872026847390390065911308166288318177920326343984925047487584330607941158855963786564587948352084394927818613265067241595525215112091258948873406972291327971433923137210924003956068082502212258868166628624947186487607469514946823324569766778618886484865206436545222694841390595165257184589474199067013404555538138299992720607251001198645212946734353685897271330745344767106387670787170925197100646936989463749970250809329399014951481305124982594268120324878315218981504496114112907389381989100137892373843014424401302892732263012052918913631788222173756968190792191423147229431891158232707500844552852524240701752456902325015564021493613787596825043059988722724912815142563871210273389418143176202232673623529106742395398332034463388923080196326886678566414058142820699783839605747840867072108012703948114145049610736722219094914747130205179525775175116892608195969830697929725929130846595222242412292666483044440109777824612252548233327309975923499943953371055306869164341725964622385166132630132735968851900204434796406690738939882216446159233090516237960127529428478679661354878971404645092306301326296581099718865782025741377162209096753563652466419302745196304702897772316492842032244931678687825760646995059172378436178440981229183578386801429497979725210592837858574144545447342199459505278159973082934628236583364632778664208007152271056072904072260009106687904362912517648679558280868056203411686860048296343648549998879006734512917703042949759604824220964446152977373283851223139820080789622096793034184309553950898145241550054961613300774690364223674740956673973974958165878011123997664264437129005089223837533476747265793538938117771420174796390705389638561721023659670189756675412739125243746892913953217888161622191218366248486443599708692282575153581795606945432522941384152578387176940911262714381044131449196673508214888405969307822502134267345478287178237902332232468909657641637993151679483829365992305522747780115986076169690116041336638858448317714166037639362721783751744241591591823610742621865557578795089907197788578456387209129891249941064298284544722605699926382967682107862676605283630706677164401610606783245480469482824663171985662419993662421556204759448929672491830552063604174850704442974427424797922362973820683743147133593132516129284418636359962124695722745425589118407614591144763297625114390344407125669923049895917703822443528750308858918393404746164244179700125901185961832266850786723796192386200340003882796461300840796193699938061223806440814430236191791658891626771764794101039358070452967804880211466597972889213365369849020702050768565701198486062056638920901233429427721736085074228056434399438729814796445127877019004494872197544116842127596638056912174815932803826290278085239654707502390757096713587973046697819716426554221385613566217536170309969135311733945662283243503103283172948191607519739725876891339524111256135025703982620711258174492010781725160608553937696097594252723556905496357455239664036037392063572863420488800886413425721093471736611233553213396707427162223164828712646267645936997061677077431544746359828735739043654698317454674504029970752410883349382227357272384298113244178339591756892854763606591835447089228747062153362131785150064495317779953829884893044128084041217717304855704492060877846690329128828181969296282597060233246824805623828609688811900913284620220305652071961550569080102116318540704863815926285889732282663527013405881932239684483451276095834995331328398456264915623966816573097615447407701782096941242296563459458017431270540306757477376104394063448815072784927156333293970484997409628375861858233543714364344019094588461500236474301104301397760146821767464434424310972678130003757907284579189491025349685164879839274833568849495709614482686090282146141884230777585685456471211937972264071774759995829878011421447207262081987718961846450991393224163364372830373722865258397317499117998229873839459766012931700766964845006401165702890412312852979524221069545838999357354162441012762067383372854281548004088348674)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3763492480381354750471275680257,10304702164991478401066422056653314,111948763651,301056475002715806500065797,10304702166201142054406405964435977,25475914766627096899847914416869898,111950074379,3793203041324257920268678074893,301050276302176920407773710,114095002127,3723878399419406515654096589328,2357267556681259363553881133585,1881880445346907620353327534610,3179184781543543384335481311765,46773449806549502104435078530350984275945695023639,2218609808767253543252852675096,2218609808767145331504047919641,2079960525695456527984223687194,2109671086638305654581802668571,297430878405763610013012510,2466237713242430244858865783327,2357267557714277038278685790754,3169281252668854067275066937891,2436495720376259463441191572004,2466273982050450724810612576805,308303240906033336071000614,308303093296051949375623719,37634654943360616010280,295011697718145550341771817,696981374102783336584288512231770889916971,2495908377567178661045159596589,301056916859763688808911406,302266581756288516842918447,304684728327017044555895345,37488324078818037895734,37193104116044647141947,2060145021258005580073207796286,301058836456188620449813056,250274653576205597506572867,3773395991840173693417729036868,70456386216624323759461067773664432712,3729389543346770505,250275686881884169804550734,30551231273631593894479,115170382416,94768239185,2050233037134693367833318298198,2436495720376259463445487063639,461828554846790351815905881,3367340786149004507199608328794,30992789678531565930422283925426779,3783298311641415349487571767900,3783299521305122794244491121245,30830520495764186554687255288386143,479948568225676996370371169,4288379048182891887777912722018,297423793991242607867564647,101210690152,696982703249649478249851455884525466817130,30551159007139205190251,479958604479581744309408365,400169500385016218778800750,70457359891139638563532955323616924273,110873776754,86177714803,115168023156,3733781910583005487027845075573,24339961175909507221069350174233206,25475914766627096899847914417197687,696982703574227489305465605738508566008440,308312981777792938081489529,24502240263406274219370601326875258,295005647204108173386584699,37635771961429442105982,4594210436187886208,696981374102783355927101626065835537732225,2545513032866859723422497837699,691534197451419366315262964140858274222726,1257898213499594034883698889354,195868859424670205243167371,227305210955793596409877132,3723877189608053071699988222605,101209379470,276871759909884336914338448,276870283918123871910335121,287750321236822341767762578,3723878398533908688737902826132,116242879125,2179035628556287330485604749985,250275096586322322739139241,3733780710070000138483015848618,3763492480676610742045980365483,3773347633478683026015574561454,2416716485631858351272060949168,2436495720376259463445486867121,680641837828544599656069614922436250604210,2050247543801734959974629413556,2416744296976998106867177788085,30506011840789780536692826153063094,3367345621852282965716307153591,25962752021863695313052498836361912,301050571432061101766021817,25962752060549764298615998862889662,2436488466673677724694029636287,253892933046530587658666959617190630080,3783299521305122734857977959106,102821302979,696982703330828645146361929322973008728775,696979375635865440794415236090395400508105,250273177998804856796091084,92085710050098570939443299844217933703983968948976,3783299521305122770042350047987,4288379048182891887775764714242,2466271570988042082564615312131,32027223089113253712645,769333011496248216928379163497947561173790683093930841,6302376014830829173299004444558495071756925490551269757861,422945294856144097998244534475767199709510294916014755583157212104,422945294856144097998244534475767199709510297867782152102851777534,1792741509701276275938567590911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 14069303899743417940386895949621700093864717908335542572789142040828387519555067036843361893536396532808690025651895368916373139804562935189858229187421447642356939916369801284025153692786015660315235038721765504802620555778861839168794616999220850184189255297532464318024675782639501422305352230972286167296071919310861265935628633559430282837249046931799459928968691360962094655316681214091971330815684419392991119300746187413035153517200857897639801751234010639510794403373690877326384583100280901271627527234077316684857697380442534798611801740967565474054762284149442026160425687220391541120522388398652279803994441940680928977704136374063716118856904409725360420904083912053277122033237925511373872357893462904885099733765211862992580888192975175953992552625310775433461452267964573544636930501597337646866152628455148189118671764839486508173701751764263597159616087700766468902345200634118329335873749735239709094103815024255825724101519042578159139672319046388828413159154537498160194727474767200122615776061994481841838438609574438542131754309481306198618000270718730412271323514968208760316500238107299320563525463168826538131166540670339929777733311886005738216552489513023138675825936938747952436077434733791727187972970063539756926797570636899045579898374074318489795389747232924928963743196911157814214381134585469749101887112117547464423501325924007155615812103921412531362121155665075166740766541086354684634813592901079611247451929258483516405137733690404790620370750580307982837680077148753974720081849210349069916952511834676628382530083353021184416917033600625447264473400794679523995804508578025053988331998248502351830202415280859919995943484238715740455773941765981614600645413015973168300135022191672894561314424233059272276719790093743472957954054487127338070041741361352979399603037053852314537889663977640371677152707257860758494391056520382663324039675361838759838611787816263989200319812699905013550906168637802592008689037283896043207126264296412573996717425286198951110133827256690030194782776364530245578622942887272903853498546492007464989609033321271921098678652807391953407254248542587506395650685672309198195058123830413906915312739227969814666570331520169607155646428317900741240551183113880140117365070044047106349448095918950413977139886968492441433379655417514193527663320721171332006925380399215964410562564068981126042480381595818142407969081002592028077340233170394451903489568101577393860720152290533884994385311256658932656737973517330916135870550930964826669444009077142100417052717253053442024533332132720169454229717010943341306400336895729304884470879939162685590986894535507232724284963947709639504662555082784774144882368767011347532482611977044868206005573365889240323729722457209682315447601415007215783372802978725416579756447020764273709958060119545382217596579794608665318691039065841039319433801097227882783668531319953730611400207558003168118085336958683358422916908621794667274524717030385913729698383265647893423000056012266289404271018474341710021051974192277615295164190318515170710079128023374830135188173206088319296675242215221602490800396743879597709333819091450878122575228153498425587344476557614679933866709746165270857892675700766478900435497748202799992)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3109780340941191465814249509951,3763492480381300654491941311610,25962752096817538850997489246409854,111947453602,3179160593728676871368181159076,36749337333016075900182,3109852885197285618142229107991,67798417171261757632956485501488141595,257527913670278155382723870,295010370093037178250171679,257527470516024240295744800,2476177510334501825987165656360,305885979580639835958940969,114094019886,305894981663805400258057519,113020540208,86176994609,110873253178,3793203032468739777818263033153,28558900526089675536221329599468866,241814238730091270764696899,109799773511,2268127411667032521142139196744,461828554846790343225611593,3793203032468739777816115025226,30506011840789780320504639868671307,2416716485041508486718147040588,1822468994867658184605565195597,2436488466673677744486849549726,2773151323824055724554484061599,305885979562621037255628193,2466199027616526871086307972519,2416686261748444168401519416745,116241765802,295005647150034184015812032,25962752021863695313052503131985345,96915920323,388084079850297972158830020,67797605706496000835523644320311875016,305895129976429694563030474,1399389983110163724950298593704313502701003,422944090486426177749676327980183790684997929555347040533646808526,305893801864919384413312464,34831632655246777521618,3464754698054845873103065190379208036824561187244855519308652173989334,25475944477188039748974511996179927,696981373615926283982748220930853237167577,111949288922,2466271563903663596975080740315,3624823851101936661010415195612,285340734711801393967175134,696981374102783355927101626065837685216736,83086648750900355681845256572353123810,252695751842387430690395620,287123632921345234632269049637967238631,301057360662648111433389544,2436545287220325404174139561449,30830530401702795198825277953578474,489630011036498777707058668,84415795448678549124482310457865508334,3723878399124258614864468776433,3783299521305122770042350179826,70456386216624325530816945786311742966,32470161148251430589944,301057951030489675896198650,30992789678531565876407676504610299,30992789678531565876407674893997564,84415795448678549124518348053125010941,454574999821002989960435199]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 39727888681373741595083336209510801602485312367701768821642416341853396907849146803422139159020953797565819554608052373789350728795737347083260474997042215250009716243143305041658408635183628648340512468651453877381875021370093705023432021854724708458780752784240413022492861617487708943156144976316134725523335506004627165436384375299135936174530499963685047935960725546562958211643188274155048518482263315375591433936811971049041400409806957242533730541165366876233063244510157500136637257032334582409961550352144449524562780679854797342667248802268089452551869048652724732027310231043277572466953034228505648576379753419487184138719171701789104768525615526210505938187881194225137194003997990030998207678776572629991572027736561617492224725382440075844354382523425056447799384653397997969947218464870050204684618960368547757427156232479025535063962918704906745076605872623333567187762795171406673291407619528425128839962247909794881217664613257195741558167873230396024454857475621040823130533225270381712807862858447753031113466974337507013306262915367960451308111605008016319035759338576348397008174632559743991778556872674367850173609447228335710029549427283816146228648673193868965774644991646584237480720684906193807680125767832548811453412716588839545662823311396028012806217630767720908626239378109252433984067926075982114525529691769046951387683980994814297650594629836080045914428423282194638177608438015207259993717476185539909168409967077382785330519934500595573613482076029529059598377751803517254797118117857617633620133144059100095447406469764474035478998116506083041347423264615796567225946233038933739445527868245676282471347598017584137985124302938388277545678443636479705850219967790130629322130429360564640827441868814205232830808261875873265316662696952120715819595419431884838557501784769625060591813697544160685355674264240501057548097056286396652764743624418609182132819865275734605199043932485101791467579248408354563165788591268344799184393707586804831926124808928493783996151635651704824713241147487929885774954966775434915341995197972657807019590880695167674738730376459781010190428940944623418334749418553774150956868992329874882930874067130663322896205066881905453932702584828470503543723833106199602447395841308542266558368919000835681271251801602458674217039965873197158547332383211140184459049055140717398266840198785272057321119528342321302537449665222470172734141504490951895128150437119008571541135335894191814668915433771616178920917069847865642258790315813416329496017613535141307931041958531049928472025977947237423519614691431838053843529841960317749051996458903360101797422985569956688766330975840014569769277136872496720112847283401557337682114170525226060497011423415970821485269037992541364685594732063220109825656614328541476712569061576728668368172507464784280605155219238279753948246228566793937653521990406462734458452735489808960532323779040052391283020454965883987019519622793508475076618086116815377956889403661286236282870936437069848838418996011055299906133442143514419882691815506388747615846451098983762624149234231012234708729207972004107233651068444)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [379620269776376397172643328,3783299521304906568672933287427,26043881735241000870702729293338122,85080896283817780883480220993607144971,30992789678531565930450872033056270,304674690433802035743036946,696982703574168058509959452947903105373716,696982703574108626507150505887532292478486,5709671402691565407028321741493552573827749402,1383067730532457524302645057637331747411486,5709682307680071592390374242083761383137515039,116241962528,3763492480381354750475570648609,2436495720376259463439580763688,23909826915584906827308,297423793991242611088889389,28337117550869238257199,37487134778853996598837,305885389230740095793468987,33649779844097590302269,35420667275173707650623,36601258895891119216193,20284846164662158320711406885869124,2436495720228649482057180452421,23909718829193849738845,305885979580635431469422185,696981373615926245292694270235690526578288,275660766541468856143484571,383168100815253521239532163320635263188547134939371164,3464761279871839983722759512426292188966461463439152416999738980079541,33059484033738884519863,288967363785980987213879225,257528946796050265823352766,4540129834176255936,696982703574187872805471228387572096931780,23909772878986988361669,32321614270791040505799,295010370092931624862914504,37191986873674107361241,85080896432399606458278514808098428899,256314707179050564649097209,3464771154707357105463348005941519094631581555091727815632115457234938,3464772800211914426669390160910701651982086536616306446399911379998719]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 103494536683734696915659778428436155188575190823591945028211414996323913467558771611888706047228028683406828647280243085037724595505716320281303665137648403599719758075928068163197762463942341554210641801551237803140295184149528235161965899958378732853304385930753326981143689682083979778253133357076812323847491940967913483729805724566488463352297108543235855771675938688416299488091758120867759615438017919434087180414958689008635872505107698915193418986848884621587867749317240915917469070653837505086123097495832224580766490689372633591724974582190058667242994440120319379208578085836025027533360866526606452430004275348208006798075820885529815567427180308543503197443071923498646680934749044551034430403963090301315408756393773001935679389787464589192906557288636326767182586529972453715002556420971747014371117846296047048023677844625965968527844600708274372330277895920875192504833273750505438642537982470836454081153457134477690302140205199369733613087765648691331676643633105679786371814749554974728998864555672802921159063615998547274822868623653172007450337332672510878001718747906054259345989772691528571717866580929244256948794290540344459941930668906233869918518991557018491296870141376632512479358002829773028888473176747569018338580573358352986872810069588962492993661933591030284940097412318745024413515239972150953188399151970907172755379285862620335544735287764505953265644310511211703027652654153206853005813303215658606078711059739601895855711784361092065192586609181556865531699428919000096759079580098371727591030060941331313668419161439500381583908017643088388491613980267625068539109382577619095540815782187812344988490276748816551639732985410440757189303265760997538391238357458262282322072176585420251795202583085935536913176360229582168322437014045008509438347784396089746814997278292915533847511440863292167143127651884491661049381924257135653930712016777499599376825741944198910716941894980658530811821656836776214594127220925353880973027335697391664230502456251498883163718252430494544870691469629799082017613790160006086647549618405229310855115711587478028734861789923629934601940272279309492138382545791209835761064865662533599969660274662251425716909043525298919464349993469390995199026040540502319828668467773040298194114981396443440040267733833895882568308013036419000933021336498507829787481453644831941511625985703890992312890206652596162706728721245097191734627509194485741530022765842633916541003098883174156919190180754835293068285095469308323867767753999013577127740258861734326954002032632859292671456882355312178717638467754697528002205206704951785448394509603347337283392243290498044835087573807056609725798719781966135589640882202966983032040741301949933369219357798795217632655858993172323188324975932865651009403982687841121711746232749910211175690783212489596096485262146345907061792346967699465643937177313478245564839100444198357458754797054501008660380759859885074220637348062608846920072588589894373341034425862130116230819417155216776974256514342654000649310)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [275657520292891222070827055,83086648750900355681845256565642008625,25962752021863695313034906650056754,2436525943521749829172438079539,696970071039894946381681397786508253993017,696982703574187872805471228394173193689146,2436488466673677744489534003383,37191554706249824999615,34240472037204135483586,102822353092,3793203037191682791817545259205,3773395996563116707419159271622,3763492480676610709047746140359,301058836672403184003356872,221258367996216803391903961,32026394321216353147099,37486702611429177891037,470287197922664710911760612,51628745605305293265071834339924750809722871258053145431120263,459410703171527897864083849,85080896402675740690495679971961870733,680637185043761743939122031412482794527118,33060384698677232179600,2416724952245188739340851321234,28337549854633500842388,6302367043769831216138325226028161314598491495376201849237,769326433623902865610743279356893822303252288223451542,769333741132116749360827951782713838224036590696143255,769333741132116752019283943352545584031650711256832408,6302382013201020692849483063394893939757161644452908505497,6302382013201020692845492783199685174733313287634133064090,6302382012835422254282710264477286947715541173471924591003,769331915280909800077863626208320287061091160340175260,769334107533365796432240931735569361485620644238989725,769324972122243753977886144040567704237734082471664030,6302343099623354460201322961646341030552707505765761030559,6302367044866180489714734810818640254133701548564545149344,769333741132116752021068854822417660419549791126165921,769322779200710956488882794113092941696586660712159650,6302310171625554707836766795274380247807414161550941493667,769328991653214282017765741370065853187547148270049702,6302367043769831216152282606791460906579354864319356082600,3763492480381408751883483224490,85080409446555291025279223808734009771,32174472690159508330924,34535655966782998518189,34535655966783267248558,27451890065298370402735,34535655962384952007088,31583672463447323908529,29517529023204852636082,232141651671581512439568819,36750112020318482078132,31436639013189729229237,406215605132538870822869430,360275537912893099765471671,340930363327552033328273848,442483380261475680100227513,336094070185633119124134330,324003335781555780356020667,442485446314837330271345084,355439244338615427194231229,355439244482730615270087102,423142632894712303955417535,423138205676134613663029696,51628990873447925517289311523091617470090169263744431462947266,285340291935918021595535811,305885389230775280165755332,257528946796054668970465733,295005647186089374683273670,297422908529495076428683719,308303240906033340366494152,279289906697023172663089609,297423793973223807016081867,1257898213499540007081870236108,1257898213499503969488221247949,3763491271455481050856539724238,3783298311641415378067088447951,3723878398533908730530352503248,3109856503562975099229216086481,35049271596843900279592537636477394,236630168396478300677392952305434892755,454574852247050402700892629,493256788495342665231178198,493257378863210619048630743,4278468278593876283036271450584,115168221657,113023031770,4169524719433412293938318612956,105504414173,105504938462,475123491568991181428038112,106578024929,484794307758040261008234979,484794898125908214825687525,489619974782594029768022503,489630601404366731524512233,109799381482,109799250411,109800364524,769326433623902865610743279356893822303289671618796013,769326433623902865610743279356893822303272079432751598,769326433623902865610743279356893822303241293107173871,769326433623902865610743279356893822411380460722199024,769326433623902865610743279356893822303195097511336433,769326433623902865610743279356893822303258885293218290,769326433623902865610743279356893822303263283339729395,769326433623902865610743279356894117667372031131916788,769326433623902865610743279356893822303195097511205365,769326433623902865610743279356893822303245691153684982,769326433623902865610743279356893822303195104760437239,6302322144247012275083208944491680238708570522920133532152,6302322144247012318647327765154064986173258949550918998521,6302382011008099127367604275481816048019685730269372488186,6302322144247012275083208944491674192308350831517518797307,769326433623902865610743279356893822303195099123292668,769326433623902865610743279356895445832945338219633149,769328626322406442348527043387486866058709243721816574,6302364052075979605232545388602591630333940184976144865791]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2938250026204395001570945089635690495890820818410405988626050040618533042043802125134043465341373285824019729672028096950629131549916457326019775054522009273921531105283039412855799407586336413692565525986901111796789648184509947851373121943858252711178065786367611277572011781243177323838922449261927341747050706673162880415410793848251044123108589683272837235731605641465418676353066656451152949499113389071947522861428993716399537232616384607702869556696890808891994681792662582544406557407585650583195843945990727919890207003714597703590180891958660500002734000905505682739890413556390546711297234280033401593333250081619326389448686756573125944471559442234501761194501850002384956578634834155325868668760254824009272238450511060006543852273367428593653444677657669123089041124725903053146953675795542482378068861875972614612025599404854154676362343264333448975886894596245668496999946649479877733004320955479190935864343290147988149295388524268899789239020805438734637633469922691934410235691748680551308584823516152372307020668375205389833575085581049421413991645818102653209416013235843842044083008997188826103215257202091718349945699164676094713230082051277462318747276996372163085140790629052503736413762311943498702279848982646362540962661228995967060375418641686899326835946338775501402208947717411059173530429962772339711583242452714698043791950739530834774216154982695073182127010928083810311829496085476621368477119100627154442529563148604687078101487985476412012290480282167273599329643430506434642242423480834401561888373519512159691319847431314111497126776684056571452328811639694615368413500464216788805397851176951963812511390933984653226505507608519036650202165198666346121190245052216504632578894385081405397504378629325648010597591171529187928944733240536319879648445289356356246318750108334266214406635261529749588622449436507931039327919398540061654349475771296629087096561188710295384016895953169287213823934881091001762523507024319329565092831655291231990284862016675755974743491699887479701933109099481560395749189644037825984458353848247140938507494907005381835084802007243207092998879585325743559570914722270045661885512678450027711955922167380705711016908614800565977299461761917485058329650090148124354677085118337363438983299820662888074630454995691944927240450228941480503821881960950515867201109341181227515333803548996961424572024145578427885017965629779477954007522229263965912577840128997827767304284221714450927356756389857900559753433926947897249580673666669106454708435269468715787441775302447042185584183186487420209651791188454437994220947891954295336906609001739287415990019577730124640217010025959791338885666725628761828900200877759260852090655135486305578342857686468114411776660753487582301055390537211355109558949030289939002335718127328381827644985297684371122962601474505521642021489674543674091076644035678664280182293069893315716824094625410674686796514764421704674415015984850665441899987070238372232787891513005673581627120885747181098479596172911795260050764737317164599959527574052172861843091826245021661055944471401078896360686500542292034481418104720490397505207483814717357983136759582084904115805573772088946206949317418206687334170957016132180001384718065081379417479483144585886719386035109767507256919440489218218782105389463417297963312)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6302376024697392619989251313188741242124437215171629947392,769326433623902865610743279356893822303195100733905409,6302322144247012275083208944491677820856931293661784054274,30255578934535570725379,34682797512225863113220,4863953572553267719,93911471977830518446932362178965206194449664317962,93911471977830518446882831279061967082762477902349,32470161148247404026383,1198451700629332496592531134995,4169536812676645655879899421204,295011403236843491831716373,19797969280834683930489893802908183,2416677798529620899475105159705,6302310171624796368161153541137312944595324745760294705690,290167876593017188353743387,4169536812676645587701587548700,897986070980790432665326748704344868022670013302512161,6302292201000039277504675110706533764935494523603763272229,379627943621911060346116646,20852704107499319129676703869442600,769324972122243753977886144040567704417928645101361716,2416750342639167902335458449978,51629137954107002128624599943605702885681681835073998109153878,285340734711818994744171144,6302292208307815089441107207388734724806229690726223583882,308303093296032159240264334,302264220284781501363100340,2060145022143449308805405612725,30506962616218127946426125511301817,25962752096817538851023880478268092,2416735833167861145145346497213,28383351372886714398326160677421134303909513188978709318253362061290117825,2525695107773648276458404780738,1904778990717600204201030241950602756465686262670915695591520947584939942458563268,3464772800011169806711670561049054455252101672424929303765722443946693,2416739461273719756116578147016,4576066273292425931,34240472021809630517969,20447046011897116604632826269276896,308312981777792936201657057,34240327906621554662115,30831778316589461103425851427265356,3464738239794538255279485491716543924475062329001075828232192577248077,256319725251937743998360399,25680461966938727684945,270825064199759061132024659,37192960029468036307805,286545674791597047582169951,249913038346299138246847887147439758178,167502525477800362327216208234809531254,28337549850234917919609,422941679662473106912093653710867087615088850307668737530407820155,460619628919076135833967485,696981374102832883205835612903788915727232,3464761279671095423616818689481633799577744453743012540021347284589472,34683139858365310704546,302267467019820483630144420,302267467019816075650636710,422941679662419220615171568816378316227109348937713331664886111144,2416739461273719753907621895083,27156778182317086841773,478748793378407555699514286,35569592490168375712688,2129510768264001333967905725368,6302292201000039277503345882710748849062590716543482862521,232516193509913507514523473545081193202670094285266763163758966267550392261631]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4185520651502929602015416863740202718130327338993856197784012143119096203965564048280307611453170656180209973397042804879327152889281098749950790495793157243963940108998273513645275840799479760521053496503668395848571824982113270622675900176842249166394749902925051930393523399368258565129472338071489500208915360732933387654234007745352209909605391489114360055645439287949109482617392720230702687089210828606868552834511846323596772941753092871662181073992379110322335770670984187535252680724202701546041972966878838486761658846581993005977549917254100513901333626183608546748066083244535845872018427053901791302424440647251477193820014962330350902326577173623957083418399125495668031408175350728829697103319480033520065481784600580604173556795381811965469833778787984832227177424261879518759876152458469301855825359534931041496445092717605517745368164111570914763136882110802920238315885808639223850574875374523716274984794821930967626229725163289701989867761162147596502358865750413584420448445920942633963864369209659460105940659921514797887325868247293911297881567226991890377220775876862858405057294571626432005875445535648709206442497373213578831218341585247578650130840333606656466229945041318018574452341752789202964617026144369230949655987732116052930248173049032344456847235390326539823267358329689821095395513184057899154984563320516328855854107838067374799405338122733784725453258869273327203572193142948670892690371494628651192069396860473557213419482829108268735771719986255523779787153847094743152215579684358405265761444592572373106643414622728687210180804817764347675484218180322557606257157693472959080783196983026220641655833453020961650870615023717767859884627609656081331796898112608014136704156652887529461718578394462194239251977264228009897333019766744582281656185899872790219021307198626523419775460655468001825941873060257882876892595312016681444219503520181775049121835166945808147839877186564222771329354941507522942031459276940538148360364799427013142388033550939195135967288171942406190515761817085815553785390292301687585041334333130100564608816098322771115071668707214833909242596501438911313321676471222043686971879462527301118325000121173495420369881508201034323528582630861643355880486609662559818796976878529982954385101824218630877375990412175199071223898032991058295828825507102978631402768335787736433959370819058734278694851966375674387546776572012845332581433096318566962512279560506222511234111030282849282682314084948525516679016378583051919266250529392273622497484316198212496165508194644588194860319870668829254762570225393750660251332161603273770534731767520880444355961140389810986409000576040738660677939124654666015323785561018964449231632404066083862603559729431731290426923395822043430800306695669757817746190510001863979343543762400088781712558012099295696853446224400044129295709457270132117251425200549805325724844886661362484026922153005385206538292853311855504071125414894581145216206091878414325434635973195639285096932147544742059529402815913334358334367655190410240001626974391942694942085305209956142410153515912625194497266129742065717820666970686574276653326545067920273826537057767569411171930)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6302292201000039277509328220087214828433454082233262808079,2436525944407211570107343936565,291386249379750242970803254,291386249379627078609574967,1125555035717727387621891896995810424908734679542144057,2060145019929785945975989378108,2416739461273719729718365953085,2238410805652363463629657447486,2436488466673677744489534299242,2456291877425353621063954340971,34978377824552296488060,411048357058066173695499393,270827721143586542874303620,28383337892912577353978143518136950279128463507786718375954717580891659403,166173297343346817027320409715485777038,160190797717480926928280161294508760212,6302334118695569880107723508093866257611514171056690175220,696981374102783355927101626065837685742837,5709671416650001142840272022768066078205320439,16950613574683404086865992612748328347095571704,2047364697973484414159784232609026472025338,6302382011008099143707139413667894415689734018765508189438,10304702164988674459872449950358783,2416745504574418062178744147200,3763492480381300674281539542275,93911471977830518446991795391732414048233754074377,3921925832277013384419533462795,36306615475246240865549,769327530196178446164206769215510128613195105819041039,10304672454428764718536550725426448,4090308651047897095818109197585,305890702469599640033041682,3723985993964926174641591164179,2337458098201018016701543390484,3109858921414632362678089489685,2337514919485481402737951382806,9612937585880030404177053209725538007038655396531092528414,51629064415277877963734262060052123912092240900523525358099744,769326068471533658623684348868114674440320944357121314,2436553755900015493231129435427,2297837972314715717163786214692,6302343099623131278506155869618306546665980430569703087397,2238416850724183394544560217383,37045314008291889782057,28337495925805704813867,5397357526731373475494443725714463767805500716,6302343101084633057398511354447330801159224354679048248622,32911838036754411625778,2416724951802412882353000193331,2129514395926795798206338047284,604413935096909969432821738572785043840312,422939670842744324954201810958037937220975303204522391809755323705,2387033729982698209565729758522,36455018197933184130364,3464741532411228570856194005674533484176974268123704739540477899578686,93912497986343528045373465428180193505561265446208,27451889966313866501442,34831632655242214120772,51628917271757789008958125647184831633849592335161519886703947,5149876400598238099986407676095531736466184503417579566623250226421073,2357267556533577324573147831634,628608254103506612568437919512816461300472569293975172124856491353,25962752060549764262578405214035291,276876482834883922386099550,696981374102832883206426034821534257519967,3109856503562993133419739553120,478747906763619759244778849,27156489905753658498404,379625582438669625524034917,3464754698255467911387775391451682093279403027675484627642630220160358,290167581445112009000983911,290167877673984457310772585,168822178809387606603971444087015480683,6302292209038922752698837358808309657738613676296101305708,1862070986719092325309359889774,3464741532411228570856194005788872347389924517168899856811526926769519,37192905966481298562417,209169109619915558012525938,32209664903508998459491773013237107,2268172147088005049414071229815,259947093583189105867267449,2297859734160186512993977933178,3464754696045805482925443064020276858980752939033136302079877586754939,461828554846816746537983357,123626479682905264308842688850356739455,290175846667452899757825409,3109856503120091105275994414466,19311171596153290128352630305922437,2991065034675804242282220559750,252571818262182395195226978814201175431,422941277927938087421135225668120007094682293256450587716077886858,2287990063768852693607158783372,301058541308287839143501198,307090477604956506113711504,229723062631075845329591697,301050571432054504695733650,769333741132116754014910848499791469775260381546683795,422945697007559799644571382914497363750395716184380766040016690582,36602375944750834130328,34093618750726335110554,769322778442387607117756688805406312567652092869221787,2436487257009826217531498339741,102820191646,301057360770741099560050079,51628990831541922267296299418082574156877411791312277057707429,3423140386208718247,3763488853161210035830299434409,422944693235285405837634039997166530314970203537813519755233598895,769322778442387607116864153838075486732063823915261360,6302367047789362170338128892211142205312448774768458079666,304676020545159103629893044,23204334450932379557535878146891190,74445774203715787254945616538280205751,769327895348580307630337342296614533309766635783593400,2387033729982806295956517428666,696982703330798934589699265315005591985595,257528946742000473762340285,3763492480676610709049088318910,3723877189608053051911195860416,10142413177601617588666006243122628,85080895838114635599865756829499792838,2386991415807583766335438626248,422944291353639791696956173212278349624822567659098639255337573835,2426633290551209525607754669518,301058836456188616423284175,577178715886279451109385750502753301634513,3109856504005751019983640272340,37634781048553328582101,222469064865425113638739414,2525628612425774347648218930650,2387036148129485328603557600731,36749337333015270104540,769334106507357283422642460921759056039183956177460706,291376655703572692219436517,93911471977833841760310742130171540029750340230652,2466267935355065087440246283774,2466267935355065087435680292351]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1499017971306483656868714903001511239958932026697376763889723947605370103888067808600700423859351105319804317295977390486334049881170955954307269435243921010063571764008569051540168095539569136803562385355300161953741005375095535373068052183094875427296839749794300284950547986806794482214136258422580340552112842910261643570218455674887565267090238964171853466422264854549863509935294370385079379453539710212274747852344167361740389778643727242935645303450363126371801334229832145781404543933833740790941221386147564223860485561584269120827295575662787208431699877366775225120213589002889620135919293245394668213820925248305058722309573948303752005936107473552276434519119269988680753077731059222692338010038969836480804025615073570541150377234563387172601990379241262315427601186027477537370276323300503006280350188130301340266099270162752501919880543307677882152949568419155630008855305453834813492864776186244637259074140027864736697483420252806656189232767729935983337961302730026795779994576822329941227521074347646199511188210382611191959829596252076712653782760554590593000823224476339253130622858401197010674985437613732583515566909267589344065518665528065765208511036083313648469704423686241635633286748406031890497931714645794425931575068772507798677338697350920120628150098924464107858021949081869931266051884750310258065459771449562151673814623537364480906687912972079017337931209896537743931933351750753101096083317384963021673217061580376181513457228825777366891058358927607572816790130147722157166862334469850507045120575011138585539166100725592357128741476763056743535797079365402651915802716974101344536921829963366933033654246675355014320066038302145136215492191241444869232921793368608942880785839717868807278106948813810642071807869934068453953815413139212639987550288802060572925061265512980742370176223321896991211445816871636298387551636563199103951787032192291351139752716240426740944397140325801227532745563352972070664640975230956881579545989717272165186523207996195240602149290837508373905781181241775283909236484368444743872464603950679955277167029079670427626845056642243583627368887075687614191137687409663768207724166130682599431981389546815278237896417947766326897754619342563575148671711523963567987439601775031812007688329340412801935750948579099660423703190666616482555989683296666175934087423206440458476090030586209136459693831540110722782881610450515056846342561188203770580774587223446508334654894207637522142903061364391659917425076312454674597535178415535799838957369711920410046307563804825262767826618983156525719134569746669726559834969450496606642530225556834250174186799979204960131388813254292648058654887242207950070963221790671333411467112090025577468110387312322893364650942575682420099053014542924703815996840340868462663455203721031918750547495255482090415405612158098750681410712629942313188511736148789007696468603505844741592664085442058424009787879935595569246010605180974758794188036559641328731633824376968187269694725110568099529773961667544010831015441827042040739792045831160893538557134986629548602578404951499945688850298581799072512667460542881955300783300133715298963197891066460248059395929264247312172973832329994886251959166982983497996804005709099126412780547127316015729996711994731298598791576935818888580539686717613616354131184153219886828674124432232928889806226755505679593007760492032564887643264329849286910045824)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [769333741132116749360827951782713838206017794140151503,28558900518836120726619945607929556,25962752060549764298615998326021865,93911471977830518446902651617874747068873203916663,6302292201000039277501351472760082553583444767969302421369,308303093296051953671118714,295005647150023188899536764,2387032521352044518912463150973,2416735833167915194939288625022,4288379048182855850182652731263,305895130138592277502959488,308303093242002159461769089,422944693210810377437840297828195863708235257454852969954316787587,36306507388855183974277,19554233678300153756698561294376838,301058097577522590191427463,297428369414349415783276425,2436557382677474330519436205962,28558890586300848794977315641630603,2466271568626570575564973416332,302264220284781517201022861,232516304045719527811894442025776965718390296876108529320375783028509866860432,51629113491053050134262136017912145435715343764980503265550226,34979170576848733151123,25680714304861597835157,4090308651047897043032960769942,362686601186334227162308504,769331914656488943823602148739731285753586460135137178,6302367041577088111080495950603427787238106388489423167390,2436525943521749829172438278047,51628990840523216631384391718586055309612550621940304811007907,302267762492004611255803812,301057360662648111432376229,35049241881443712377145271124762534,2377054044537694143155753459623,25533338594227804315561,85080490189924980418096507144166088618,51628990855490454899404519995275709445180274671068149408473003,2337443590648406740186889232300,36158464879360094445486,295005647204103770776641455,51628377788416553332223685301815394090031647933956966152019889,2387036154918913922263687667635,74445774203715786664649797383481401269,36749301299813494136759,2337449635720280714297320447928,257528356446190115056558009,227304768017763046341255099,3723878398533872664338930376637,67797524626382444011397843746247811007,297422908529501671079780288,2436545286334863663240038784961,3228128833153322900919054169003323248040140123466264853167382735449166912539932818541469985398101828553621461629276790756,1904778083441160578898199503062330901904338625063331176272981344643278739217096698,1047162827116860845364280196996776610082710410077893758884266960881990613366788168127853764607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1773233160422949302757896352132260503573356683142505511864630729950456893548018355731213628661271497590584247347532536918076769676275795436110584163608504935850932868239417502983325313862491664635588484382714340426873823677041477318096490555825135667547641269660736511053517292405815503347717431576056457788462726320392808618137288003948735358961003513907635735329043548451893495737135925869963494273383799061273202574653730811850701269178618446745891925072012376674058096463950878288214112535571240061924879493671511824113365682108192574098722899645131165623952711051562433448540623274219397934674512518700862517117745011569303920794066415886108817811153896625988785779636155446797889986041332188579181357615639325461403252906666200917270642861998728102032560428133932392535986777153618510705370613089893093727558481778570467559648323759881306234210874194595539026664709985684895037964378824886753206424811216919411441796364161973010221365884353184840488779133732302614730201027547554712387729987652692737140688053728092333470429944323319104751955255290509088056325423862288439960249290202513070482418125214315724297064615374101349459122283862317895209550141922666427921682235301834661047925166388330322907872364187494837155190189248987415086580405707894645000667931635140142891967258637424081547733599223947228895431990908485935712147143895860720681637630163709096522171936325403445755320859117353119073117482271121965751878109859642623529554376837927031548113475328394134880436694279272268425512793543357790096137184295615808168350686191713157135473460095846939100330100343415786393481817408394140134104943925899885077695688770722159655746618562670243700793976670052473544636018033981460453988964720524548306452483522490368750241224759754745467041984175732930284756720510412889443897557414592870777213610442043967835993559351073510380136533951444899274650958606707176697264640051568276907310481490810881041983836152748751863390421548315793694222845771897141768502955202520465248706952486006572096009849196339473372224754429527696983483982422006061746808595930860398603958904127125036372910923434882307946308012034682405287400844763603532195704915600030743738407855045283638813982663238289353324770606234930610379473029150550736839277583548451944796060728824185767357409406442963055737676225425510681446526092288135011505515234855045855001710784090466529591824712662853339853008519003722683598672228184578335435275665585161931367518006246417923067680973157781598678864714988233452609389293571882237155318021971595472358704309399709073955845522411587822619034135910624270524550195887646923371387095199448880511351905381585350119138869254462832486695686982561030358046177560730310731127832011306344794318122072404567752091865188623277201890667280536250816803703672003181035080893492007733999922477641403823889524657278251096318924156657171895499240191831035879871433748936398398592865366935018236167463633713725981835548880352496840492623812493387036317254862068191924953035436166489674467509609)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3179184781248305345582339825724,25475914764209097524529881393635389,422943688457640048733320697268581901530720891100423027587148292158,281709381649664939238498368,769333741132051400524384370405678952857968258617843784,232516304045719526606494704493279909100265129959208267429216786788979538796620,223678285904993688700592205,298630948382921632235757646,2268149173217337386396398395471,243021246520722781740605521,1822468997524277513199124160603,1822468997524277513190264512605,253908023169185270478725872963636600927,6302292201000039277509327652150026902763402027483086069862,33797822254624552362088,276871759909884328860098665,295005647150023189973278827,299847400960540079474614381,4169536812676051048777758056558,37634654943364911505519,299849023337181873363263600,213351479155282402505389974711704526965,189996903946144450894823590656993676502179217965979086383286006058370043168792675451478137,362693684952237913229598843,299840317068524611945898108,304676020346983128644853886,227305210955804592599900288,162181069700055300785376177381485387909,19797959322906951497886674156920966,37192960029470452228240,304682366351142062699192466,37193104116061560676503,37488324131611509563551,307104350061043847020552353,307095495623888466435776676,11463802731668764458860092746629467410242609317,93911471977830518446981879781569639086767503712425,769326068516135151014587588828559920341365641184944299,29518339688731844583596,6302343101084633057398511354447330801159224381080212218029,6302292201000039277509327408691780971523981761225730695344,36750039923142027223220,6302292201000039277501351472760071672513198473358348001461,27156868263103848161462,51628917295706320526083536128608617666480210078870504199561399,442483380261466868974723256,459410703171512495842435257,276876482798848542256013498,295004614078322860752019643,297430878387744801109090492,291385954105702490733387967,459410555597559907776635072,259946208121428378947199171,279289021235282238562312388,308311652477198167364378823,2337507670653596717376547758280,3525804362518949643505245528267,2990941722028486155076035453133,1267792054142494204109090365648,10304553583165017636569135665094865,10304702164990592434862950156378322,8600633083084024112648552952438995,20608176124192823071773857920721109,51628573965812754812150296102065430553550084626031559975772374,15091123008167146522075523541246167,6302367044865957308019567718790615442243755143166552580312,9087618921352024811390322480586969,84415876746671973370733302711711670490,85080896432395979681468193672747458779,85080896432395979681468187071650701532,85080734143412215417198796830121140445,70456386216586847059251190246918004958,28383337896204390011217440855979759899130243041204249923539322104545157343,249922448552422045979533735536020300000,14274186705065594804948363146619334659224281313,124232813523199499542396869181042300533244967461090,307103759981518422762201315,1842276036823921285408309911784,3179183572322485750752964518121,691534197289090749127813928426111381807339,422944693161734599341551316488333601517989849598421173063500046572,2387033736476961006795447836909,422944692793911720271425613716657640957015849835442788377730621681,85075865770822369042751486915555172594,1881890118967272017599482241267,3179184782133857213492353769718,217632031421548735164457207,37191987108970669973753,461847149182795861154799867,422944692671282137775470752337566232065215070789145360634541121788,307094610036051128199586047,37340497948865331536128,51628377791409708685477375808092493414572683865634878074265858,280504588657422124186738947,769333376960953095227482806595270495332927222044041477,6302382013201020709183036675599940185999142801177782657286,10385851542738602978499239236575521,430393531643407235837731107,305894243703966059134755108,422945496385533494863246790585195656517614036972529838906798547241,305894244640800547561447723,19797890041790804217986280237179182,14929596692195906993150097472233776,122303824079266041312295784276396482865,232141209256012496925925684,1350389322679107626046644106750268573065533,2505892903733876423708277285182,2436487257009934310518014189888,1822460533715320677875035840833,422942081642189444508911263915749431547087304659138976472519811395,296213834703536110908842309,51628623005671524022241984837057899528499812170398627343769927,769333741801144535212622619854570505842781385962168650,5709682307679584606559359944020845526562513229,51628377785423397978975449948936886864266515812875713667277136,2079954478262417324638456095057,253901135869125508853244243,475121129304775871720661332,2525695107773648283055474549077,37340209683300512244055,1842265156787323341012868407650,299840169314225702336864612,769333376202727769775879583954841289109356089062334822,6302292201000039277504010496738351869270309569952040493416,232140323776226381212033386,227304768017760847317999979,10304702164988674333771660383986028,2436525943521749829174854394221,2387025266911683102404143882606,276871169560024181851693423,2505885649293406934004113482096,305892916078840100493894002,2337458098201018027696659276148,150218342226820857967099706199779582325,305885389230764286928855415,301050276284162520556806520,422944692965572178783311891145827820978583343493407882415754060153,263573280728146656814145915,160191284663678515975019082395018633597,25962752096817538851017276697387390,2386996251363792715008245801343,2387033729982698209564119114112,2387033728949644492846276321665,33650104048291151487362,6302292201000039277502681268712856392454610675091663102339,299841940706251251742548356,33059411971728812843401,31288920806856328880522,37488252021223999971727,2387033729982662174168150745489,22433835080338885353875,51628377710592321761318298506907934519172135831921320405901718,22433835009961551176088,270825949751560991858008474,23319422911065019687324,422939670597509118359034250774737620865540318062353544877560177053,2179039251643496560531780018590,308312981777786339131892127,291385954105731089848115618,2416716485041508486718147174819,2832519253416520878227651764645,2971186667866800910915966476712,310730685590652502401884586,3464741530803358646575102138017466467526308306517882677940137697616301,295004909280280036022067630,6302367044865957308019567718790608188688909512985542271415,2436488466673677731293783859640,297422760703314519340655034,6302379014198501022387374403748979311581153865276327600571,2466199027616472814692344635836,1822452069906255648387078726078,422944693210774458842582766060547685294996454598734843276691120576,494463942418609938515960257,2258223888991368039533508698562,2297839181240535336186712072644,3464762922363143272656656403149342573565049409418841866248246137594312,3793203037191682791815397777865,51628990816576145501027853535676841460184625438467460789215729,1355845140529606680952472286009100484780532,14273789207412799088627459738562970562116592120,275660766541468859902042617,165507385172163413744974829268244242942,2258223891500233344139662598655]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4278414339949291877911107070347415549050517884002686188144433328185569031707573697660746452057906621672091357398567137954769903575900359809456580174220329094307968550910252999286988205295514822020730492205600693804228617986991307336150687502530123281190606134257468320244572469328715067463867840750326828199177642095469720334174017189929216041035904926974604052298299052888975847782085928291877111542293343524682951471881276036301116154001282603903564385871696700567313132649124416525364588535195429288190937440798537216838710410069724395244626948596537033316379670140487821394717847230973856076703721851910105558994968665820471123156595512082204047653370714071495237033926548026127814748383828815861673521918654891144778848255624731107981754059140154143411120003738077869965570586225304066462385838437621127202047010048311775574752422780635112621721063332213572036577418519118176448770310019321148705924288344284108215096952136375718873406548553608213978775220168204776133212392761157603502715070998834304313186721491767624763253161491693806374145827243337198737434933542282738227138991397053687961608869555825056843934446960890807539561226508493350538341738104869309196152035737079322136708358695047100892528147962190018367352307721476299419057993010806098765044611454942612071410922466337835815922318018876186310312408007931997604539904786666171513844575121531590914665178163989150500444971692572238983054048448750231896042759486241882898461277700632106126573094148049016404577300715708681439336424537585342285677803571803461225085514147070923823145733255257729893592111807167383074575572243763752001416723947947076010095676726788776698937189633078689288585514553959247361869946893093153566386575603095596157431023404992016811711249447087954182706640402980896763140198338149413927528949454582935146652172130231324903295604429003671636600655869295608340010430250562287746686056612504552915737388863662670481684406907905926709642405683976429259871427582197873122119123094489326772174777425732803437509221816665352828198787847244647063250994223618397936037542299509106838499656598526187272051967645810536452910832639367597751988587923821597582913644003075860977446017235661771954907613107980805299695827105815129856076579316414121647962242058502643874039334997979159088612948162446234041504916470292100277987717668583962677022397039853566199081963253572355491047803303394750139768164409970535116803453395299339395410793361045478550162856789466756637721033015822025184058815769908051551656261076416551172404110455996343990827048304405894506327773536767310395793417996104877232871945914150460347339048996613801646008352732134579247245897318540567188837001217043897161709379909689233555066611988442860337363467071175601415522214533549206992221562917871729661974072903219389729466650082030037022712657530758278537965506925124085892751895264893320058664777086909003180468758229615026514729296068212622729370488427251695091522898341754417477609086739761999582563053416435480041213356980963482514631159880966127510826108095440475351662356901067295749678543129498674816269005422424359439911690290181162395888670366345150312978624967286132937362133091219783604483923564209981773527883762920179573021576555193381159149732538735850085519725313522985078250778377813763047404100368711861960940447837932575903651343313763745062012699102720848617241486797347675986053000784506108694448991026778579986952050646044586997794431546488432448686287243394845662017229637874366035272176027979390938881802060586069935882024453642121367080039819899163763738384961188297320409465040102242045427838440731841463074408629513)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [304684285785520993186751026,279289021235262444668559924,23204492943530348321450127889474101,10304424798714567805537474441618151,769331914433481477216301156132324184973165249994957544,305885241656822690489344745,301050276284162521898820333,3842681952546502449131768652527,769333741132116754013125937029919393369333709028336368,3464762922362603828239960859118770888907044152294694984150255006262011,85075865770822369042607358530655429373,2079960525695456534581293458260,227304768089831635495461736,11463802731668764458852839191711735638621791116,3763492480380958365525756191629,305895130102515090966094735,4278471909355921905637562000273,302264220266753909519623060,10385237520852339971038999866614678,504140810923301187240764311,51628377710592321761291067939346420517509919323117734859219868,51628990819569301790945509486896684687135723730714201744352157,1257898213499792219662293148575,1842276036822804388299722302373,2545505778868499283045303821272,769322778442398498147583541422803498570614764432892913,1556484488177976777413709101678283904585123391159774388952641193566769500353480003021131064319]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 534149338078205884151500811058665485818806892267154192423817084759654924899734651921738281294463634714968269002304203036220900686300715079192848539954146155996856355846743028314706559861812017246498738717311931460740395533360513488006753226362832964353295109697595065851216166534492393874293589884670120936813887312726841594048821223269623231224966872832467093020866821424474436995771416078142442750018205491389627043513723712067976991552361433416906467622716896249864386686151377786581388790061674607409153840198611581444733687651409147756290322439175564600226783963591862784624837920186536839157319327558650594852314763585306835111161828326357666486917873796651896866666636387618179494187012431577984649646662884984570848739544396009350345837507502250299496292292750959692456025971375392593162111643224979742762567015120315649521525609669026728400601910977673269988751632458628285938368452143040928753608193002335600308904769218488886676343790465490814213965173377618516265975761807675704485162831227991293593642162048638523108023904400657078647297028763905358673444244643012849969732526103023295975241313595324845677086795045715446422856315349291024797677431180297081539145622371450781850033436961886003410564427703321600793433164418392462047107517048238505326950150260988622420969313485609563823193549679996730089109804011954291142237670822900516031131123292369293187095556187992266469563676366019948301782046977985839948976365611946268591068800803456698636305835214990122886830467336604299468276004472247924227294459727909090566651052832882132729054177176507965119830093708137497455321966714518891227433045922780516008380474694735879760060707439420950045981984675663635842801905680171102991670355042286190871830002977591031007741141966699786505147926147815734763998285298941544009528027364553491552676575479284375064380315326357412681128791292269186895331105749742422620673957042573863845761646232798042505142842163797866223586403600364333975220761317031774157102574825492353652986041512677917170084473292232502475762733590841569747863865558866411550042180854783640725295587476267337523460912264714985424705488819028726286840247139283001848697014500378978314773789576509014236312888367513641363070735116017784815540885629190935373320012094730771804703284733410402245421633351813385943293333231207754273700908906869275994546325676677100290754325884331557022001445048561336711882970958704636070201117966282023688983263982493804953752256008184110575716373109524173092709883819461969533741843222200700024497263078361965232631663118146068997030554184576437766193037870441725920228717317549440621470760368465037601065576319525417053519621368959524073209942999214750472303638213985776712039927979008839858967781688538444791347588042007613072625789433102268320966499856735900528592330671834540354294036963742945241474869689760374532999593456644464899677918153530254321810498255002982278010219152612)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [276871169560024183193871416,162184639830051325739460424228714718365,3464754695844938209433770981786568229266838503861738069066378739590304,224883374315408254658487457,304673068777850539761738914,769333376202727769775879583954840993745179157053711526,2693850619857224027070871643304,2179039251643928925887216886953,224886916450593578097124523,51628377710592321761356412791027047990457554766556994278663341,96247610126081259329299407096051071090576794318745274303780222738956202696677767556190779195133142194,307093872184388361979372724,217627899927345770741671093,769333376960953087251628024332637416774637237005067446,301050571432061099081245879,422944692671216286165312861698171355038121874948887479833188771000,301049538324314381729178809,3723878398533872686337485448379,3109815400085126236027799545020,3109815400085126236027799643325,3119687488328099291270843737278,1812555803146926324958976582847,3783299521305122741461758977217,2466271568626570575566047323330,19148912316906225125729595191338181,232516414446687964351087908271261745928257800450181236944012151015453633422534,295010370147117773816505544,28883300214535330769677722660807881,3464721782338263719726703407814604165284636583004810413031469894214860,3525783811222792113366019253456,28383270488109596672670573656483297223496115979564672409758507010648319187,1109328481019049873395005072596,2060145021848301399228006278359,3783299521305104727055732286683,2436495720228649482054496199900,284124281611710407660217566,3464721778320771480522722742674676127103807665457810076145140199728351,9539021569127734642029468761127404498922441171769309144288,9833260712973985302834271390340263862177239083228560762081,9931340427589402189769205600077883649928838387048311301346,10004900213550964854970406257381098498712540243032368882915,9710661069704714194165603628168239135457742331573117265124,9833260712973985302834271390340263870147241461347805439205,9931340427589402189769205600077883657898840765167555978470,9539021569127734642029468761127404506892443549888553821415,9637101283743151528964402970865024294644042853708304360680,10029420142204819076704139809815503437680437690868061840617,9735180998358568415899337180602644074425639779408810222826,79549735483021018678604624921954215001298226168746530684970219,3464721778320771480522722742674678785884317793783685889000933479818476,51628377710592321761291067938129337284753012241767666078393581,3464721778320771480522722742674678786857992309095833341493912193410286,3464721778320771480522722742674676127022727551901281530694273278813423,187009140609789565319109740407664410100558977925388233432493581001505181802625845954815219,28383000808003759968442144708570820668862965188417421686749964736277980404,2519868375346619579218566111838498198671373863650146324582936677780881625399370997,1862070986719092312114951922935,165508845783010271029999256279255360764,28383000808003759968442144708660023650985342081483752193727024765534938366,56377825827973983315199,3723877189607782855722345997568,290168910709783553533027586,422941679662383300558546187847488449445225721033575494825475056899,769333376202727769775879583954840993745256137363170565,3367337155829698736953710191879,37634654943360616015112,227304768017763045266859273,2337458097758224101338476225802,308303093241988962637882636,2476177510334664025948669977869,170826488021975358948819046640928826640,217629080951382431057454354,2525685431496448285460955178260,14848506667860637198618251117602072,19959772940112653673016272932676891,28558900526089675608296524681815344,2109703727635435256167126377778,51629088920236004680608269985945852569899801116726543402018099,3464749761139365838632036226297043931224349401978821777544022396118324,189993080028248285172042033896545335147148390912089020180787179148998214359494745877849406,164842446616102005132628977885848905025,32765309057824266593603,20527700222100896050873653236737348,93912765682414147080580636535117288512107266581830,422945496434573342670480934885009463898429036650806167262530774479,253900693147267739824006608,131009228995666241923469059556830515604588397456301115361489681723315754921283096898504121729153865358154775472135686796959390395978713408997,72021586874047712022599396546856434672324747004249541703070107266824561763734471592322466625125728788551935130486538875911801424318501784094811648894463]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 699693321189408174753208872119074865918703905623067360902331251189559588070686821579543045827572434612544462949847474727021840306469144260592228456863261076584316083150490001138891243849464932009037360611976368242529070047331386491270290661350215576280589227091265469005652141889673825966712594138725704705835385533501851339519196949065099738525468830886686074835844959823638519164863646135696648958320405562311450731803545933135111681872515773012863126317402492935504751924440728152394301821309605823831837195655588327748068852251541081397383004531807169452423271113899889236372745212139629174860492303738713743552572717460667984076642540577904100245107929829615003627241729309422188240710328537158079669395366092639383191069257320743848579849042053065527397464429908268807349496430548904812291856608328631276600696983151828840202693066578863175853668585248653282702965640623576160374730499770880043870674236899527649614309369263468061422932570148612953726060960108840885225579471140593995974762022483062735877167138911094365998011682390401493767899429779484011350327135255316337723750460320082511189534917057415260724269940617933885951499359182977252740163785068251531176603628727783261030383258475804201345902881657834331538651959315309807561596705652096068356603955203913909070478375712068315936438393626657638585001074725657492343343450906140647721403703797274372675352191802614685128161633594451193225570224031465020411419852096247432158449798625990620495588493577986496189711730517207898033922293388863163495573418147757043365635650341173632196162207952639914338931487295142746197951925197328573879975754821164530451287403967225395691535356178168147727033330214435854246475811502683338895417656246561084184578250617370991218816971094528577448670035030351155123210427285764734177028919349621113182770449576468934064121785042608986458450228562089228459637645995193135971335098182201800441343200250051527954469168896866100740994651707075450435752984779256469639832425795526465650044726298213612275752008437577897617259816090705212006032917728200938867840100934927261072670527791679500778483449773688302558169522696583766202606837510569994636199745366951194666951101865289559066715368825543423168268064514904263886620143010471219032211217349381508380990836179610731006875799590051135075768922438369475509675070434114693702538361049489318515077551689957573476949065521688250879572332558755691070312633679417279134562155683480541199621071049570550076966711330330802601301634395168690654877063196796637204174848614663142069052268683605342464954465948047585194624551813706124354017177625169655465928690634630762863756838587034948982434771371880492084863084130470727494571355878248198601264404099189876763021322372395238589151591050679763378067441268377787295992204344377326559681500483934308586083763162442779697609323038296488896083205421728078990355886101016695179141867038211856303895695520116405060546886904048260652701858140101757339005182592558095023526507006543668384593049787267894167283511256554136900735352268277427053816925193612994731157470499882867764632624062868206668532747091713240144358541709801910250257788889974878090288036861068491628317)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2436557382677474330519436306056,3179183572322215534766731339466,2139382853850607218198875580109,28383162620341114032743236714639090748487230425218185647389513304109622990,422945697007580751732044158738732731776157536817822611082990724816,6302367048885086810682209443369898809986071346518569920215,85080896283817785163665322033730823896,1822460534305670535827316451033,2466271563903627561579650000603,2386991416988733892787251750622,4040782583748739252703300101885,3464731657776014725325159959349353492302797212750578064210575970936575,769322778442387607117756728427951231226933181205325569,93912765660636075597620767832832747631240552261378,51629137924171428083840838582291939261524984573239634393966339,162184315222353895374032518914072782596,1822468996195931855299094816517,51628794645170639500145899038855365506024480331555057799145223,3549170796561999624,2129479336930903436314551297802,27156904261108635739930,51628990804591831941109977749959891611517309106173347666470700,7234148275665437799058514832293339486759857532005171472173,3464721778320771480522722742674678786371244194005724858657423611537200,232141651959884456358717233,2416677798529620899475105621812,422939670205172300234496362231166960286436451162853984782071244600,422939670205172300234496389458409017634570515446371271418014476090,31436566948994058135357,26714002281350650701630,301057360662522765765617471,28383337896202782876974837595211979481117382592118506926058717250699536199,422944692965566190645282202416494514782807321728241639958704170825,696981374102545643634264981916586035652426,19797474050411551790983690829244242,222469064811362123680360275,51628868204948562536185948855759288537225859943604883744761689,301049538378353181895599964,696981374102595161235836397127579852613469,304674839881480786272724830,28383000808003759968442144708570820666868392978467039601607439165073991521,218841106508680543764784994,1822452069758609631605758142307,37635645818847963883364,27452052210247781721959,51628672060496801730778800210989115095771658522668919974143848,2218584418816050208647251273582,270820635972375050818725743,33059303885337755953009,3464762926782762428582428099544910596777033596186950791283725362145148,257527913670236370182449021,9735180998358568415899337180602644075458981779277483222911,422944693210750499713974584222093508100832417115676508151260784514,2297839181240535331790813046674,3464721778320869569221920010543485962777527801238367785996050987886487,6302385009644083379478238278484571937239823152505379497884,304685907621590061551495070,6939909131819187138253712203080480131475061998665164531615,3464721778320771480522722742674678786371264001046648572647001350416289,221260138991747494505654178,3464762922362603828239960903763822081962391884732025102227979594508196,36749301304219057399719,307092691520710045159008168,165503977261860363138932825953897424812,299841054757941240663943086,307103759260823717947418544,422939670205184273586704835261328999991655120138676920834647009201,164839119984004684795064980793152120754,224886768011729934822811571,301049243086313020036261812,301050276284162521898297269,224886768011729934822811574,51628377710592321761323745683802637900383216978736685541631933,31436548934595548850111,769328626411609405861225168110859540711436491435943873,1355807253637117919983243959011779775309765,6302367047423585173348647906915356434502501263604729915345,3464771154908224396927472213070497670138005092052780720134326991857618,12716844971120566107806363240887725381137655224217129812102414589607585647463667626233438966851547,19960307762851802840660115499067357,299844891680750355571582943,2456268906358843221427883911137,3464749758326145246618271455537332791076878664302688765167571729786851,3464757989264459852375422815985803012571974466789669676093844204693477,28383162620341113983694397383153812456439720393004162608921405526906644455,28383230030087237103526710577313308828093630011466607834876445510208202729,28383418779336404717786708945749353428212960771758682904973599369871370228,28383324408001122261299258010106145757858379047748584101884489058920048639]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 150858446009551727799735594308273416957100222730074373099784601400043204700748621751862106857200313871478040445052876891105937180426742691811209194035275932885192418365489782678552176639449985144743084512138036306555791617012601175434341815492318794025396246042413494980533005881487550383061903179980367484333820094962230425150510824352513595909022318383140644622172032641274534272642624587374296477891175305129025153757289418264405926499215799409229821524112638713744597829322433430662114558305375495817516091773290102832635916297159895408306539813219816318181899406842964890247616830918323966229216378787047121891992612213296856332524374531670829175434761809889358128979411357939979003004620414844073727705154677730053113198229968699971893252150001061600841145008411267665899533847401056320101448938982775565676137905858135999583955000618294317387583349055699255515889115832992642066991592970034710804181845315212071749681376797430672892408697705495101029975869296819563775027222786630626385436439370567417366572713893868248962593754078243766739517378659117465803321675527516169243041728391100104428883851180330319517272897537698868941001916586665039573243058215594748195737882447442982801656073248494381823716421010563120068139056948183942214591165200159486642379178711059697748801906964511638660756466534764234791437588344996683006265920866725624225695079828322872411543804200424260700491079322115196171817112533027672434401590975973083839767544572791817283287899568858000624592892224585408659068504098669802366807709680077804088811166981739561288095986563569722204261803029205243083534065331413425680857870089126267409462866325664978917849334497070934181208678243667664972068314593719603645482056609811758903281878114701450622110768783615195461714613922946269166399875546739605112925179126591823852712345631079798884513689499238165056820658577809001332053564240275773551166607379903940817748448662623461428846123677243482233077824888815352584722705205662676644545672429517569875704345253979525031128677060752203153847148063584617834297737087015323731641264270908439413167242444793470349411168373164338855858124326245645945432783195163846263648196870922897379846980155405840770723517755560988436798255764983506801911582429354805160078840880297255035745432942795010900905231229695899368039062182458162795784905138902049353290816370786281919237207883090503247809390171587530101415764656480682852352879417834409892909983592472575646546368227935895531935882754038255426546784339389143248668275745230753418920619377897288258899463308660773791571905746364358569607293971282870438079054502864540262367205430788031323906517603551667824512545696504018703018607309296911865926152880415768959946073968845095996833720635127663275117051224462281295554106451875240459683385055139438658664973761471149568299849214465831737468133299978283429839387396257648025298782117841337101883164557335586393480532676508267944427717158311216741731575017724078959598692513084266371678945373741072825731118394028896282062518597388684423349810861039708206281312639531892217262649385359307919716308550623075427135391336578829627935694147490927880306499837973125942509813556163398473061296309502871148)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [5709671416650406791040807536913847425306732546,259945322245334287285594157,30992789678531565876379096182630551,28383337873166120808917172158640327625306542854922130430251626867392653476,3464731657776529649813201604513135596594543120570515445505307543480486,6302328130556559045703934060346118778427870208855828474111,270825949499359412725262592,252571494337902819915676777259990657282,4107749086650345734,224886768011729934822811911,6302292201000039277501351716198517816826670400778245122312,37487135018548069378314,33650104057087244511499,760343313274623674438515747765334108562040943325882642,33059159596418252712211,93912453384847813585346405164983376723663738513685,31436548886215157983515,422941278099607519551647314696020010188780134028072101156774095134,6302367045962083536017744907482997984036706035995292346711,1862084288445315304944275401051,252573441568105699873661650736127027549,287133369458513521128449748148562962784,3783299521305122723869572933986,51628377710592321761291067938129337288379789700611553602513251,12750704599532807450414379955692933770882485439814995367393472417747331949193824654867042755619179,22716853391916786698027702912461164,3486222926243858164775181658480,249905167870109046894199469206602000769,2416716485041508486718146390402,696981373615767788967370575634326090688900,6302328130556559045703934709432760623585947901103246551444,696982703574217560394166525173456816286105,422942081396894365306115100567912616072192920028252397504302819827,1307904922478602649604617967694555249877160475420893784497845609028978997652404879807625505271,1904750941136214439210828181115798838635130106995543904751573503065833907243133435,1904750941136214439210828181115802127147640352784511001277010522076806808330250749,20122368936631224314107737525561854,769333742202623304268757396701408652242507794482866687]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 43433120901767818145587886468700825476549512289049846216222739524429297081807987871541308395520629217566685783764497594959131437245537766753529329504057856626043502049644709710981017162670609400518786187047191998186453521556689145939305856502716773021537086105170200745570145921001713126022431222544719000156317257834580734064974392254325652364124565602374446335640789988175342129117858889171962483619803275454954624581739088374825801523698438958416475901271065479545412630145681933823782814266954380600157427583969404942658805608749880338236094289552560825145344767816674067078660273013642730380306323835473760461111693221716573614486515224114000794293497507921896226789922728049518184838983001832863880605902652795063902192022396141983613510277241205514584587522663300723607021036334694615362244121056113884934545901901394278791421766935949827208315879301057470118100802833837890054695115857843976024681708506286957339565297027555295934039475191823422695117461091699280247592535766340800775361803880926946634257572915752203723759316310978571467474340991335540944975786868637925366540954097770676922841445426168772455184286310855374032565365743101500255280029111579754539133197779150404298565321749543893788002083845592657838651008485133995542414273938164216904963046307768144626561106194412580759038990509063844434175473979072917041690040061899382640826017819912347661979045609310653339911599924162536074709147379323934417198532885063509946758742549423150954816963822377504990447386271455878012958696424496518799318776586904458688147146126631037466243589496808132379216431733441751141250861115188524013806214748777933832722364124483264379270716713447849812025576657651987138886314362813140486149245982161706672668626904488668526023785423510128394729213894019247782634775242658794553094622170732115929713662718231802604935681545347315534788480920248226921971374480541924755547294986955017348336561688300439977841166933061784076694498281852405728767146778947216391692439904105262137976918104021070850824110859173469522194363068523341769336852372821311412436103289693211394593142481190259119059679598552078158467158776506301493534954341058719156127292346831740976353551464150851504591845488102767877691473582610482026577173065033071650094656126614270949191441831199030084638175744514552651538434422166862446646130955285482915731877009303781415176750268037929834917838075837175359038295022447182203809236339941428804381690910992410706011100984542045603098931286647182046442889410951481888164832019271024917552344659506097417976994102302110519187188250248562141173925560732081125810569070090630334174194535852854667066079770582598982784251498830657730721383045862211422929351575895134270272532050777132014734952042720484623400026832175615591434616598619322701141528308542476717851146881389172426427909447496599060109611937591410291064801645319271169862137818367373749425535896550763085739511311204977262078621350)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [257528356446190115055905281,257528208872217734170651138,93911471977830518446922458659683940826975275985411,31560687224565371868449197105818119,297423793973223808626895368,72450228210301701258760147431847209485,297422760919513692418058766,127825671862582220275835735734470482126746519020889433042477182003648963850575141751695892,1904750941136214439210828181124783786039747581197163647981660419672175043486362144,2297837973052711591900341217830,2337507665930563710560560654998,9220546852599622759398538420189704391836503472924705729178,6302292203923310177448398452787586166446994732457135843995,93912007369943842972873658841045480645118209436337,2387033736033464457321937742514,31436512846421143694003,93912765595289233482840626147072236837268392389302,93912765687858664951295844909902716225782009178807,93912765622524450502475659924934791598882512579256,93912765655191557726885752417418753912332260879033,35126762546024131373754,31731696813386354174651,37339507038185021811388,37339507038180726319805,37339525052583531096766,27747164064665387051711,36750166096499361032896,287751354254497071139171009,305890997725591199973976770,305890112173789270858410691,259946208121448173377923780,301049538270257989645085381,301054999191141112865401542,461828407164722774384028359,221258367852090647583959752,259946060457416992473524937,295004613916182279050865354,51628990840523216631504175099669740574073159390652292402916043,425564321925098646422989516,1257880076069948437562737535693,6302316157936127296405065360947687483093510648568489847502,769331914656488929201607387547682549102020885592287951,51628377758484999799686798190275588479725552851250503808068304,422940876193424029518213086488419872631169814522767998713002076881,10385802025136883935279261779667666,10304672454427731124352693495114451,3464762924773991808521544821886864846029011165518167901686500769278676,20203696703488673520364641367894741,8276074915343750101992632363330262,769331914968699361981036111529181719475395602757069527,3464721778320771480522722742745461507186083127254277295118095332485848,22798626846204369433636498041350873,257528356446190115056691930,422940876193361172525043940350262877478368800384592048847922539227,680645826567266807663659115866879775746781,6302367045962395947922941615617971677978618187962478373599,6302292201000039277509327976668578143338561685170389920481,92085665628273277064349482745000372937073917471494,189495756791838498529886651648398121910358298051880380672831564041285576315228730054355719,81853548186593037870064481060550849173017295072009,6645669987972936477448909573867620760250261709086668237578,3763488853160777663870545046289,28383337892914385036582500776128828018524827384062507926596772107367623442,51628990804591831807289171675773653035394710811342283436862233,422943085733172028636672810548139846576947268413708500188071078683,2545513032424336043826134100779,2268149173217337386396398955318,307100217990371337154734904,232140322929408913241156409,307095495623888467509521211,51628990804591831807289168352865922848725316095559800129727370,10884005153190320713434165346983912170620529550,3464749758326145246618271455548226479359742670668444881166580978428816,51628377710592321805968795547386610839808094148508127491402644,4468072241212074905,302264220266747295265827781,301058835699517911549029320,6302292201000039277504010496728450767102435311429111917515,2476177510334555939558418131916,34156845569445014835367112732191694,6302385009644083379478238359752871725799883589929666227152,1862080658273259230326254087124,299849024472097779044854741,51628966284663177953067432624984617892246286856923200886549496,32321992601750800542713,6302343101084633057398511354447330801159224431657747098619,3464738239794538255279485491776440932780868161606464161705633502604287]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 22892658935024357139817548494875195966053350378511033804349467257237414134032259708618066761830339082982869928209158949750656218655384618118521928401135274544576214070273256232681490480211807312096220368223790871132503567763735270404779190405706432552847593412339124273509113353102397540556363387123157702591546204864151492844809241891473594783998585195088338234587567840136293138637861718084461733149405059323154804312411084312209253793803149785712015777959447881237681123164362585032825276386465550711908738210208762781174274738085887201929662388548415680053095986604159962758674447014146347048335237800670601433237545651326185300349959876204378507336025698247602611639387584554227421916410584416968081961357906503991960826021029530396966291880974331946030723036760899750565436095447117935221823376282402972594740914275637977615951158440992008766241951680191573734138149866576769295779501850018155231256300990140997887502492961966068614533271670004658228718561847449458508966698533583172773152126560440008175202104834586993502469530551883095059042022397982194947401087983205534855784093272776160387820699601894350344212718878411378112703963543168798429426685759348081677364025483860861169929960680420243689166384763829115356151815802182082233235209823511521763178004079041878242290437536615677642847034597941540134995821739160686094411242277830385073162913015051844213458476867496819103423813369418420053519128486026330684420165497651099512265398536519633643076526764302762316690585980395473138498678546096107218148860659454523658428865849297159906117691350508692753978939095460137599398020890737479939463372981516036266301712627361281574350981978840673977425361008446358563366823452587532905270853095784415090925421351011612084401625837902587126199932712733166336937578112155132940307179428265699258794320472756415803863056543290293789341524464838122586314785297079049859018326704259505327946073697965927177732698379059393102492777369560260105240700711267666911652772495536226200286256728540519264825326454414916470441047267686095188111632626479029362549300601920393155290960405976219637213424293324815319624343952519422044726163445925101059448691782761284389992618250635688609988860688267792289466117203760794458898241370396639001474605329223292018556362623830446954664932625523816285494058842679430162766626608288217262201542582911951358259343476802893036970427837630427961079530799040118041554942078065650381735922524175401350580832559674535886829779739208570017829687627638856281518786514406927374461494380153784139976312512804565425678271033335446729465475111793180808751928864718690169232472029564962105812425885022917760791230408694303459118628664571708083972748942135945751720522225465491198756213718482072070603223636297433121780347884459803159694371201238622153590974466513648733201807404929215323036994577530645744709674172226005210730140757141652913537044218277098506167218128413869260851046232801448681135318035688902396002731091502086205405166487866458183971221428044570903653813119851199555175690657298602249326604450485413655516310610325287801117008312842454015180682368247958568457539569690189711461078673114282904988991518980812529390018829405210514349429187774108911563661708659235718861339832452263323070620570897278520497923773736284)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [33060024428309432413197,19797979183146072394007623774645361,1901700787110355823382979292275,6302367041577400332402311120797440118121910903367089663093,3179097725453571856390997421174,19554233678300153738653375117044878,304684728327155587585944776,276871759891869938404863278,3109852884902137712962876288306,305885241656811698591149367,422939670205172299868496428549150743674889698576543845578476498232,422944692867471506232988278918523074497592937170391476952308002115,291384920349360462299770184,2505855422015269322861316975948,11463802731668764458852839191747863407794728273,3464762926381076957383026765733489425163692174509205229006037068688727,14006403423132898435764934128416279280176999772,422944090069449690505595024274447884322126293258234872676499467615,2297839181240535336191007436129,20852783346543937684947298684775778,51629064439224216915850212196604591937725584177406049875799395,422944693088189780984702402166173467612861778895626225010867842409,422944693161761542490681356785885885909595896932388763586937892202,3464762923970449211636291289015609958950606561746752150878834040384875,276871759909884330202279276,154206675261193696308501428277889609069,422945697694222579929969595497372562405344204566458376646458748279,422945295886124789725952540001161794871073683381217214969524399494,307104351340303661748006279,28383337896204791745719526137667290283712048609083630560403332458253790600,20447016290455841378974566117944714,295005647204103772118822283,295005056854223827994553741,3525804362518949643507661450638,2971186666981141018193452117391,2367221859996695764190116359569,276875449258699078823488914,259947093583189105867468179,2456305175609279303395256872340,51628770164156658992315451857258993485426056060552038328184265,422944692990071141829108166322019558490058112872065534878535003646,1328616569487780460457660047489807103929855]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 253212804973303212194990232059502965989341320124747283582158604566569726520724108721385960630903964568235988946976199433463814772350188130672368767894822968216832240549112576634982151381573009752723362293515344564659726483240643865258385853650867394345104094711947372536754626105814178897503906138257126819651445458149092086540022755300470439946900529290027079099536117734195882409792924546910419294507296455928934795613505085914356710576419308792355669880492369909696182090545714730249662990941591873310430929250811583290575278275316564592526497966261113313470353054194469372387614280662725683973870029824437476912522227538902597339404063820743360094745537752807236385149345404249024550324180325272341080395178916362277854237552483615901455327428141767853589223709938335753960677302549126165381653213837143633403935256858103644380835308629121377792651792338486376104097791042978187333540200323250348871554471577989962258184304899190571957298226042417689449829305589005599222861069761985252876445270680226028727441113788239628399627177410340181988548924452437658273035139538834909584371886849883597647414429091922437493524003562714715250630860262477353166243853027659849916642288546518812845726045432478595833437297501374175681489662475812030298009760434546653278938511391606794680522217819306410877240513159382097728690042860577774172589302801456973779819709134468702812017672026063332388179445221183079734930314509215566138018517590844754830186664003933662758841397176100790429861176875971371090269880234847857264228741310635993220013993762168421625901534552408562018443273931972753695081955799024136385929239970256350010039012397139498567556382644940111123474470850088162246922498685858727986659810742922597572544389251787903972266669771774256054129997775123331767190916847024712845077103960064425132996881488663775324174632525847319017345075991794314239120481970434045719276421735539402083087485208617319466364720583863766153762441075671807517369255846575126865227457217888783271540755495336770942620528217875305421451708257941325907769815281515656200610994242076156290959263585012884842828263124828688928792485103127467460956372907579462967653019654322528979046953943313752495708570745367015548648896619706087256523412993967480805992891634003391308832505472851973986244265748014133305075256853746828449689290177149206377088752276473732444546382836687158916562278147877742912922693168497539159218760113279251042801688045020654766684454252473578132768238975325844408196568141017714307558943130374066023914651556887817968262939327483721300919400460822234943938798665663085324636774333657209719054049916585970168883707151875529533570729548157486084535092480628964451188886637289930710686748315936854571204374578370759939780825528136627512681121634827474192734269152276006514283039618221221756929741931792740624192421754496495338727161944010868571520116194759329947755456766767026859305474478550188049704782259293649598113053935183212907342963308137603701955660381823475028204202063227891983678580220867608316516)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11062481899490220437428360996191008725929864713,28337297648655785635339,28383378321313242586971829622368918584991913077779047939811622844095933973,299841940598164860685463064,422939670205172299868496428549154800354907434811362330777699364416,57423041123474037110689204930143907820578213715733962666184516721843403360437434446816031776177582336228102123080,57423041123474037110689219853240952290077038304349636344801857351873542031458124138398242826276247646644276964944,2268128621035718097731423153745,1372167394649112762597458120581828032474780,1372176035442074700882658120015388145299101,222469359995307095705202455,422942282264149897679899581422139986554826437214748163787728367486,57423041123474037110689204930143907820578213715733962666184516721845009030426611573062211944775739920828209246095,1904778083440904449530227069282534928639081423290194630950067493737531238517780381,3464762924974662793864054098444646685226078375572103059202144659058683,5709671416649352105732954431192502249542791164,2297839181240535336194228269053,232515972694475266730880210916738260950388709208905043768005131494343598288895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11900319354195579312281509901999776975966678595893893337943034340865219859250761962194489972639539695459064399709302073615952508607675036020940803203995011553012285435504572589807751253234146066973800514606100850636075116604121709345844849306845036740945934582059168014895411420267088766501027484453180480027510576057002379294229979073612498090228366029098297819867968554054346583409630276670702857104735717746953958995331952769534392528785205778694908753291452212234326273714318078537498721087317560345801812957880253221182815278972485164198299926592979400797614971253329883318682104028543187703126487171516144929708845581357607322262502145595536906914583613504683445568158037498543743874201528722237545657586043577059784008248662625097596630110938993381719001342754914294824028252966523932497148945165186810793871766842534038544382640496543903534645613816275099455605911516024579144210398419475929109061404471237285759745052897887866880892652448509415350385734909979727044938826716899949241513217534248631007268121941597321133561615839681569687526612454841257148100964799527932355344685925047584348355919528230798720880661293922500677994458242953756337682509783949164766864330088185244339214668923311584069366455007741537527365916055271898868108494214721820305818200388797214477991952158424175086858070886765429991391603022606622967394933323486157993409105678248607799456474828655043939707839972020304334119479770589468237816609747188990564636176686792603038779129219169330753028018174266312595795466047150588030483762337170196765796941465323879353846601527000819427184992168400069949955847913948892891470259386358891479282926852467860550487430731150403559824002366895803353903926861348695180213219405885103760772164158856069770155513540017614525095529182700871715787381741789721142076918205696490130251308864777480264758515010289436015465942919624332264161941596026512226554236868815751797018377347833070630166610501681073655053967502846332339635705934601479935632902898266413458164094995607521969154247488379594417060554627120468483501333143687858039170215395584627961724248214555714054949366146388474133726961749187875130623666861877340331109104967700534476708059739967668416154621829361282344970718647246954257242654108101920247433103950648404225143428723240450537918946203706404837247471111318081905068846293982738227142496746169385816061689532594414762854575187060378580732158327272173809777212165824966855060313082667879178636302745493681307856657172761170376568078174213234236825590374994429122726555491565539865969416055792882483533019304261919018483601790973442438268187603238239703753277378786877441767627703464937342047945114775209759136915088821444877687419110660788967542336798478065636569104831167798817999830712509684978607942362543157395912066993059635299567178106156)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [30911660040108546434440618560204888,2416686261896018120986900148313,2416680216823981986503558213726,2297893584083135722607916265630,3464754695844987279223363910298564336144982416169313904728555071877279,3464730012271996848535813303765691426554949754701529194650979165417633,6302331123711912299393110216875064897231931529336202735799,232516304045719528213628944111057538178846515698113454506742148500278247829688,163514354633383330987262670050824368314,301049538378357577257627835,28383378299918468681051956141553269304945932634288169784394632107998720191,14929646209796445264594376769843441,2416681425749801598933709664498,422943085733237878785195210375473890902610131620334408271555866868,422943085733237878785195210375473890902612548586151577841705824501,1383056429903606863522206991780063234109686,3464771149885929878688328768835562403843241706983185249343939930632439,3464762923769459326521421549711484941222841980554034061629340471931128,232135009168210984311369977,422945897874749480408064163216280638036480161349591831722092802331,769322778799232199395556451756297139458861655769362716,2525695111463303382172450369821,51628966284663177953067437277282632852435359613793524831105333,769322778442387607116864163741597276466346553375338810,422944693063666859175494926743263352882480020174947969524901228863,422945697620623878929105136073173038018751118992917517364862005576,257528946796050267701948746,28383000808003759968442144707990881493702869204083140008962058045953814860,14273859962219257702532802738476301873578815842,301049538378344382580568421,24339961226687048228242968230932854,15603942059547889250551618946358992951034498131515770802682525874788514412299654279558,1904773562742318672507611631401372546602063593764263605466730290308653475041653247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3557830958650355749065623956122895006494921900662016859225764359168213195753406670645215005896953834444888134468735184064611537452180259420779329215216303733006838434418001120569648074214721151321127741808581701541450917612982363485092508026467183146388833613823637154722792927760208156759894295377914086996192807228704808963103254429268496535803284277688166745340656535944037447616037433114586512667399957735248800219628384736566613339346967066916960296925291788671186728113031093861516502789566463901509893219651654387873557976570022296582800100921587645568863600047126027233980742650119761698434023864516087027836660703506821281176135663757657753158824860609519106084033673088052268923042998245501093291102352779968253397897643200101468614920358478398031887309961478884115195875272652057299455223678417237100474888797231050884392991175452499847955631587381737278226271332648102103543417677651155586577870614978831361942128128746847489967181016345167509621554475220928291235923577743422028584570207171902413652985350236875303182682680075135460324547928060765554891625318092634748395660078148383735825276083302711071017174055272663624998083558204302178687715547163378155289518015475297508689744341588888899879580233216533428018381138647980102378162910180281123291586604389299521478828647056380358190487807038206628621049604275097455155128878211645219067992314661452686964547615183683114179739150188245152359865583158872841175809075998660749420475883613700015142859419601845056852557355022107724658760342898603057429799117830993384001845934835202652108155121574720414837563388471757147863218942610824313505524461459870297872244421803617235063815354736991149949808421121956161131113549868120296499794368639201095254632707356429217137537247200228557544260432599995086084795562708386416744810802224770755499473281650826680929856944329255213077578726087506980992068643967385504792677577072198845241339661745928011015325963470822520216211344264354282760265367737332003545865697964031401608370880472238241729249156527004201683673985164183235630629683762562925566892396088948474644681706738263004588102358086105669931886631217525133772545923774842593217816604572577447302877659732803864468805483197258372409344092890644069313916412262874747675587346800416590277217697932567362383750188580649015621447596414656058863443588857308575712667780419139126233172048094984390634062947308319459386441311908808779652485948100224791484640731061567031878028037471433828552985585557817782635418442614820776369446369375439234057942029945542200843985531057868778548376848819655806861765030253582118054253909926300796015112991879486377527899200551360776116500697299252490091555310628854539832320462650597821949615637513496283127285850135555438085596107001105857233576376223987123903592497353359715463087697620396362590446826286627586812883077071587928153160320263577456586428080227496434113897819660683439280906886122705060151427760)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2386991415660262021921964732997,307103759981456849305907783,299849024472148353088270922,257528356446190116398084683,301049538378357579942179552,51628672060496801730778800210989115110279506227807418452685540,769322778442387607116864163741593144161365914190885685,2416739461273719729719708136246,305885389230755488955806519,295005647204103768897073976,1377625202690157702019061817470090410079036,51629088884306447224181552457731158555576752624046053919437638,2297839181092961383599183147849,18824027328157957710540156440851274,232140323776085643186811737,769328625876217292536699177284506482440838880469201766,422945697007559799644392960614038594577077520704657243974571537259,6302292201000039277508662794664177946592491218306541564839,304676020473101509591970733,6302292201000039277501351472760071672955884258333785863099,6302292201000039277501351229371164886892858778669863416765,37634672962157171815420,422939670205172299869031711799375305132165133437151379441354814463]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 53100818882429302175532307538309845348899747280397541479361871963480332234241659156275616209677997307185686964119228021615563930842611496947799915302825174253186818730581063473359670051366447046432872702970675878841163947033103714782308594924168291373541395107548395403708694033152523280235867566890697734399602877950762744025815119935255265046013159373171179494782728350567091664608352870039279473908435183611081932429892147300609769267619617647068580768861768514865978548726366355913310337179212115540580273221734094850369331313702576559082047586405753370816955963896112112667514849792958251577319032073201800681425769648351272188156846080019923745623956614254436241833571384900216124490803752605236983883077617783185826140390168316344371891947676346712611848414642082626356755639090645087442561076170561786205292463075353215006281754712961531806868163279763304130119826427756265790296363567160006024841677938097415848992659553818749367643362088654214225867108276768963658050991585296805025552899055745522048054513835830305873381648105013186847925611365983662137809292435087433926818535346776658278797767775289343653410030244784878226841959496050394128999755912669414259765225480482950302388130891458969434949739980437332748689656310201082099519604189660072969453940590983584670213297927212297602727233519577147635945573130959611948677046267912785082778262775911053179315562035011916367291753816182309087325127278272698321479892752036180936992363062443350603597195865660304996317502506277942844972322065391574995785162402887141865187661633550016247524272083158399270113154380079269848452433428124612706654363259868521424943394381741123497806345243450596781947662971261303752819427942949663626436579529058975055870550254504915116188535022191073408358440299589404683520783834254872290407144932386620192071036429154560371736179584119291460689018400104260194319201102665081391862663482215321380637023600212889761868286526359445724677858574383680317298381733077681795691017894704415460298657208028456206730161102987838388700670668873875168175119807114908435720074022777172795569086835691545296514976968995073124683454723862376319771157729125631261850943005825822509654652745208651196250331258891272463602911398212676949713183537244612227339688784915550003680857039163153598779699697147152608472928601613252924303591665490437734674333389458326922832680988338929950966069315990808125632794252321029190646741666524349561537841785168756855022708818502293870749527741353404746722788317043708750678915534416032887319240011815202128174360266324390658906337663072633109705774828622738232716521060561247376483526767824405755390471871448801939262826135419691506223183512761978716648569789200039580392784856663304714611963091177368260524001691594158335068918866909927640537684245636998089022497751975301179571676265754168218391022424315561641611896854310852601283181426380027112257672071723289782468439175876068192)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [422943085733172027175081964788601297219028242139796533331797619715,2387028896198043255503705388037,93911471977830518446882832487987210047507242693664,270830672514492581113639970,307093872112330767941448740,252573441607618231214372233678394143781,307104350853815922052740135,291384920277302867188102186,5709671416650001182430174320750046927195124781,15603719709787868686015104862219820764833191377761782349318638506670050202481994249263,290168910637725959495103537,25475964284228668315058909844976690,19797929608717460338546900405564470,2387025266911773189790659458103,304684726615631593969071160,304677643984753749980230713,2386991415808124235677608490042,1531978879875396119094146993419586847543779146434029605947754750642220281003859836057967342652,13828062789775710001088009932119039520344323135,6302379020410953591059081517773993934594934548787451540545,297423793973223811311678532,280497946928776286155486277,297423793991242609478186054,696981373615817341632513648589788972856391,425574947808184233476797512,114733454310287781233566183637665365503833002554442,31731822944967077966926,379619974628471217819825231,37192095226146978182225,85080734143383199721626390246577943635,2047347418577496177410013833326671870899285,1219699621265211640888660802293052218520665,1350402616338675437877422097699664854398051,232137076788919857973081189,85080734143412216007620714575462937702,19554303001731214255016497054397543,299844891680778949317244008,270825064560115206143390827,299846662568260596524954733,19797890041791246993900453969015920,305889668929454577869042801,2816296123794149039502907833460743627860563513856887512758578116566743044855346294,3464721778320771480522722742745461507591889801043766625494888351183992,6302358068323213233519040819932965510916632984013455897721,51628794660140071001816690146431731927360258890903610304640123,12489680591534613516787882594708682994537510018,1822468994867730253194719409284,279289906697023172663293062,15603905025986841641462634328214883332107466466563049653285001030425682389054822954126,3109856503562993133414639056016,253901431413351854534931602,83086648750900355681845256570205648031,504147303042217865340859552,30992789678531565876365894257456289,691536856232048340511687632346929394365602,422944692793911712598274392452151707031238252331452859796480996518,10973262587139491819096032550400008889999766697,18824057038719933631408865756591275,10304662507381364878620179015972014,422943085733172027175081964790595139212705615949152243922218136751,51628794645162600973515299813674443394065390580796447518241970,15603719709787868686015104459774228775237567534653509830456184901030392091435579159747,257527913670269359289578697,3464762922363216832442617965814543774222352615796584226368573360714955,51629113404235101078397840343698084329704763536195495510291876,11330118039871142568258698216624791912475997608,92816461081100220736602829895634927973297193432489,85080734143412216007620734373381944749,16772011610451488073078474793501454906436498863,232513542619166801661478055450615551634831858757480634620948671236098781099451,10304702164988673973479291074098620,93911471977830518446912555138188255309399304975805,680629209026759825809280760204071692907970,85080734143383199721572292067951687107,93911471977830518446912555138188255309399304975812,3464767858876275779884369160264666885789949555776537051646530079045062,379621450331966111025313226,409033895032272,769333375979720298516280606100228337801376073675716052,22717497199323296941325680724162006,85080895838114635156693484116245722586,769322778442387607116864193452157186423905811442152923,14686178066389815158552351501170141,85080734083956028926662957472991426025,15603949470241600438788127460972825228659322118586353523668149963111246952036611372543]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 26620531277151634000177173588519642207091721837552150276602259390556207536607712807931280501248668626594369079628902101283113870478568191739952371432576998205518049244044445852633562109132785941643110413438847223224625501873881424425736217531410191017209749992196284448683532177504836296905847402975489829847487767717154785790813090616366993811677597862944454128162341777028721240190245692968275509684637787970697773719792322577609180504450259235801266125363103247080712507565901756003338723505271786863035364887105504302222827671230624281139865699035966231914540652711277146292937825174497318774470715827288969090784274677997415264914255863148976210470041855252140531691909311195567161522802759984514474030338240919134538222556556625611644822750569358313645849897593809961721583497695134885457386936582500372607753781779909825613698523388196999743236701810315949030996117387305375891827152928637863296309199302842580734223269083431969841862238201601735140542306489163397034329368433472664263877545715428729070729642539788455970846785154420268777735421202027550353882319290339719459946768642638011166994071277289300217159093173023938451843485436987832036390603563391365475248003993948297447362759295260386001700148776094820502174136456800263355612829917729779616767049435544113566785938347422431050559902769234679833443511182486522585793969793839537082503951636078865979707351514862419084561793257068181615852013275430923849537251020182353645532516729517978776866828200217450938090811523389232668275646919421174129675886843671127789290004466349997872980296273174998877035460671395463957844115196652126878140703296085710433504702598323631273021187233307043347315179974921536726062944235026733535275012375523288885214839291720926521718730398135789637627568820033498780005032494455021627567125871603854657563704721752567090820974558922353128719252259881240916423145954289616217785759089852782649904835126661160552167305047778648858657249174114380420954625071593267577305485308194528971374312959296899497871673700719208257505989085685255518754245857429691197167708072815349378508701494204511738896320140364861871225272911397355158487789036066677525152513229922852976788679528543412524753398382011865381402098014795315874533119507448404223419553507274168990179087342931204924083497572550003973750493883461722942748366835707603431071354853066922561064716186358689087993878001272343522337921558220171264597557623972662286880958305551354875330821253772314820357518305899452406712842161799264962819997071780295743196191934583173010479601403837793128977389726891339143022778339679421075293520756550753949910718797691116858536692095353069137871150249920195443630694334850403924992876386543446254900146821760635946716434229280110703891074869871141672698052039195980114778934462006838100890165914666281214336650568560979880676711203167448343558487097710508316907229621438289191292237836186780396343669357447133683577461093956338855151861440903711678009621618823407375841862500152770612907952896699878479001721315524289402817553559864855781186998697288448199997362161212992089278775078766522319991392627850649753171819098685966800721845978806985490782897050403169029876)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [422939670205172300234496362231167122515997880777962036369726649890,46773449806549502104435078530350984275945426695717,232513542619166801661478049453708958256804459313226783351520712733807921280576,422943085733237878785195210375473890962037297249308674924387907227,11330118039870736900258375333520554983353333416,93911471977830518446882830064822908514022203832088,93912765595280593014060466217991737892169880680219,769322778442387607116864143924879190306753840633067334,212686865177167964631703080961911338823,25962752094404409668349484321453896,6302292201000039282955174507373009291311692517862663239596,6302292201000039277501351066666161935869350492055458265065,1047156360336005873976093050143111695680069313439175337931204107922938265353919932624179279871]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 855898749560959025120440263832297715717081091862460886982269799230198403870073535860941278189890776146763286919306128379595231906799740316529756659161253262674018629591101297041215933372061040809610339786505679427270432967988347306569219743653664695430973138096876483753861196246799819118132078928464146049039371523717896511158232082706065925824085209706053459614479664077698471465444173940097295945932716512550365592981090738828728620451347443026738461238399415609780526972171780334323499816183355625164821466481587370962777155064510422778462797324178944434474309106565044547096903367328708052087843053683680895864994330094558513192734565709953140075281050526136975840698545579234493999601943141160638825142780720368413648912608034416963659179444167525293077082221211395525413459369665298681234903358418328930680811974817960456488039989052412396085223091743457077551189703082896685107976153353155678974056239046107043032452016930444798692749777423314058190046031088237155880733477554867183464527218869707306895131990082252738743155574089041174975238486969918410565490921171944226678469012760201008380286525574677687426271800741627469710409323296757119698006123515356746627626013395104958040957496173377788818608726306378046257614441002403807182344343766835513290265028243049716448853345333630872696734464410116661347022256344840882435205366962087163903291043952049632274806836037525225356333966671427749421450731748642735454496698796772362494247797423061596021714289848903467947867638595287452980666013423097953779913837054338395036046877643990614989160674744095518670540585882834838758991966161583387156888586052016535431191512161243087683054258730475062929273758947813456705403640587018035569543361650557138033707030035672625171368224629199045093907617391178057201823942158162592285967682135651664579386629434071523807015065656094280759787943316672667295359582033190637520323905002379899923088680759830269399026717843529174640312449380619291835439156002240191513212490738739682590645113054191145041835729011508372710218487920245655664807974510792416288341622803046511368087823877748626718926418066214560193985740886763666748035708273190429507177320764018620965130719463434089033335955881774646544906025883829316125843615763981275682422397754679628423627830720251980715124090914730988254482191816452492597412582612102572763600025832937619475906069004260128758470276537761140332457813458395711627745905137623351602659535930910119231513625438444438292411007814762128196312416455769005034867028847152241791879532724829602550158716658135024901602858518209746621587414716798788791196529344846766766681157474450249093792227629956516766299004057485809571019987847463673390170879795921090237184551578218294613842009580102528176897953917792262461132083435952085345912848001639772927930538327539473489660433007988)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93911471977830518446882832487987210036509978933317,6302352075799385086108376304397364685742616982042937931858,11463802731668764458848001716735066168262637651,769333376291930731295709330081728393618453134759442520,6302307178469086269879699341357471528202871646903189387644,769322778442387607117837818447447696095526279961655677,6302292201000039277509327408721491529514685171332797446526,422942081396894366036999772707210018750382748183944852729553500543,422939670205178287275953688275636401367052283724126469833329228160,37192960029470448073089,27451890063096927402370,275661653156333624854231427,34535655960183509006724,422942081396894365306115111454954515598063980831908595979978553733,769322778442387607117513299884116091924395014426474886,6302292201000039277509327408721498786611377721260079593863,769322778442387607116864223169973307143778756778539400,769324606746714632553674117158470067580211604439185801,6302343101084856097517603885088833813350936482271349455242,769328991251626625262428807445966433972066682479589771,6302343096333325314149816790656792662736612639657201777036,6302331123711912299393110216934486021478813012968919546253,6302343101084632986619779034892125563302329339398753368462,6302343101085123706459986252566532241970208262609421220239,6302379014197564374755482505451216727685228999099861449104,769333375756609400691430409391978289194233201079630225,769322778442403942665454395294976435470750080281360786,769322779022239651380862683164398110125640829075995027,6302292201000039277505339887033034949463161860454020823444,769333376514938183281015561497085576344936749819246997,769322778442387607116864143920047766943136403267271062,6302292201000039277501351066993031309898307301452398475671,769333376247329240898648083798656957073156411747482008,769322778442387607116864223162716210451228829496392089,6302307178469086269879698367762194053813919899380006271386,3464721778320771480522722742674676127103807665457810184266718849939867,81960142549409504091917568060465958896616836096643494315309468,78746266460891523540833643875783633691572430109077908644706717,79750602738553392463047370183496860318148806980192154166770078,81357540782812382738589332275838022920671009973974947002071455,9539021569127734642029468761127404498922549293347959355808,10029420142204819076704139809815503437680545812446712052129,6302292201000039277501351067072264309444015670869728967074,290175845820747581702453667,37192905966481294408100,3464721778320771480522722742674678785884317793783685997122512130029989,290158726161244713561536934,3464721778320771480522722742674678786857992309095833341493912194529703,422942081396894365306115138681531553260495806258458374650658568616,307094609207254655270566313,92085665628273277064319703271300948740132746082730,769333375756538617971183458114545839953294447049193899,6302292201000039282955175481047566917338895215566202878380,160191284663678515975019053803954944429,232140322929408911361882542,769330087377854623439617499823672228316500221200972207,51629088884306447224181552457731158560412455163733893568543152,422943086027506954185067621941870708765601545274483410686935579057,51628672045519331791625948816798088073958081843695049927571890,422945697007493948034235108091586698303212674045402122548411644339,769322778442403942665454276438218912546310475975244212,769322778442387607117837818437775699242798887858354613,51628770125233947119293568073477185213459260024785984485079478,422944693161710642406176937773832361918612395363444641217278917047,51628672045519331791625948816230131087456034544044607043549624,6302376021042211104730757434132547063184419649192140749241,422943688334938624296435293026379767128874515537799571016202336698,6302292201000039277509327408711588012151881180927132711355,51628990804591831807289171675449084954462419857845507465689532,51628377773450776565955247396075829191152651078973645636516285,769331914254901287068265254429713123670274791116650942,9735180998358568415899337180602644075458981779286610033087,671417487764762657520988717551337865546889028891695035797707438528,422943086027506954184978402626193664893048224108410946670787049921,422942081519589791739165856079428615275970826201516258414763981250,34978377824552023931331,3464721778320771480522722742674682110252619167287713652199533118241220,422943085855867453608088069805736247372966245068398226798563047877,232140321776483008708524486,28383000808003759968442144707990881493702869204083140008962106427686664647,270825063190952745406740936,10973262587139491819096032550291913697477966281,304684285785520993182595530,93912542587828607707829050860809011467931671083467,3169277630613869799247730162137,93911471977830518446882830063494148465564303997434,93912854798261387136553032360864828544992754809340,232516855888782281436795263614915549663573193612331829852776383516017276762623]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20395698602157315643469532517981077645474193601548649891668780563736650905216472495698419428836720269570459158595339530785853670405268253193920714488851145026584582905312146543455745722500461428451913266582832780143388708985311681162181501904762187249034999290324503173767545824935327716949164621306372307315555064450933545852976977773332212838169148585879874839839038322847879350523717766174752627924747270100915834838620073362155565950929473237151894249479014481504023714309867902193672759723619178377684266453841603747305629436152638113775846700610923202995386994470662780671006010301886973160084843176601863471164694210925593597739178224213667335063327005837488986647447505283174909006316136238130123421886868110788391827465943305321885772645549404280873179362019152932130156021610419625593960314264731963890823630955951330906326485014084626770637502934632819879367587928073232477172985518857897609334539606786344181764627499857040678140142304704364252257204264947595160821014899866131448257717237303804852978792239349849395430648460646853660017276480808102286864955505609549642815958327737488405683415109636762778863235887846777730288248131735562255256699634450055672677503908848557890356482566368551992505062018933780115031803401168452044205611770832202654592514667311868310724756345163054730766712312598249549624283046390912173645170044198103616766087939242876493688775934828649911331316990575215064161625163127056125762816162907583558006999436492404333149182464349741342068625735060833773152196287439380965053544116380604013363183604136934553278545603497224719935687306679612517247475878151424402129246457256842750411790091484542092555637777827485933498313827621743576718265703714708458027868282682774475714386202056356806274503716427623335594091066082850182517713323611141805278583367916630116826505890897462299577222676389977081563143076646632185328892312419375880259253956830509918097324423390171446712650476873910596343102929984716010317125849906753562105361005174872654087814032267586597265718183688239554785844860396538515198573198327512226947746795781699766599336624916740150461840206924390019067271295487697784597732582771715990269448652205360111349804498787409403189602959341553155395394952283419725511268593865181072601128886682772653108194370161570781796838395454633623624373811834176042004535886115261986583034438877343881122179484126998307874321653403286351291252249504204638430743759198205314410067653428643444972725847725735218860000807018931260732148567539270863563557962059461477677695586211658406853707985818032438491128013516084073543757313123728181786112002940273815309206619537144531975837474566117342590408597672002408112208144706042825317487448279959837181903136689723285975300717151277678677517923092705873563721999422703745012927768668040469766665542902526719117489638789540988723643882110981568718682081744300946739083997266310861164930134435990657524469111422771792569468679007107340208987068898749050076725883308311700747516605647951256818094470478337073826023688936116956442254045205162255512918883435228881474607973110796619726760794205089179693761379182528343585945403335867472534704307211683198665331938377311722677010941622350278756963161241293536453888478756364832044461874201015498779658024)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11463802731668764458848001716735125545112844816,275668146175924032565721618,51628524925955081728297495909230941483297096445293936739236411,3109777922941762106782305303118,6302382007352917612109111370020896929896877636779962022560,51628377710592321761291067938129277858795128045084384737639075,422939670205172299868496428549154800671844265155717419209995729572,3464721778320771480522722742674678785884297957727066656643571559578277,10004900213550964854970406257381098498122172361879042931366,9612581355089297307230669418430619347115775146600040774311,9735180998358568415899337180602644081805274276374728948392,9833260712973985302834271390340263869556873580194479487658,10004900213550964854970406257381098498712540238627879533227,9710661069704714194165603628168239135457742327168627915436,9833260712973985302834271390340263870147241456943316089517,9539021569127734642029468761127404506892443545484064471727,9637101283743151528964402970865024294644042849303815010992,79549735483021018678604624921954215001298226168689354201119409,194973537611273941077618616226393401829482651791547121783117623163899244012923310939454131,422939670205172299868496428549155125230016840542854829679487105716,422939670205172299868496428549155125348876014293888930845600004789,422939670205172299868496428549154800661954045977145375705801046711,22828264234593452797742888233357471936103390860032743338927439087097764440237292141241,422939670205172299868496428549154800671844265451081510371240000186,3464721778320771480522722742745461507186083127250440156177981631969979,3464721778320771480522722742756350543333171640805826873954063254567613,28383000808003759968442144708570820668863208696179746162133739304102673087,81960142549409504091917568060466048040391727159630734694824640,422939670205172299868496428549155531036696675694192852561380522689,187009140609789565319109740407664410100558977836185254632294281084254519664024271711386307,3464721778320771480522722742674668150924348380750985210760360888515269,19064343255906102722836430788886895070267252156621064299330335596217146345744189176518,1904750941136214439210828181124783786039742130693953789403780756502976611222534856,2416734624242149630103517412042,2525685431496448285460685863628,34156746505225290970786595963878093,1904750941136214439210828230251442964457176681855686321922593590878822860238109392,30830530399284500837718460707814097,252573928623278292400632431446867753683,287758586387105632583105236,6302382007352917612109111370020896925912128583334949042901,3109777922941762106782305401558,3464721778320771480522722742674678786371244194005724822575846813219546,83086567492464192736482694372107762395,15603719709787868686015104459774228773775664396788106960485654420249002529263211952882,3109834742898240070094595472116,10385792149422749001145461331376947,162184639830034396645680959728705977141,6939909131819187138253712203080480130884694117511838579510,769322779334450084160291407145895657185594236552362810,422939670205172299868496428549155368777417429219558099677227531068,301050276248127121098685248,422939670695588832974451164928937221823083840605786081002937138068,422940072724339041568270694894697900604311204652088204755765312405,2466273989577551046188070648726,3464771152296778414551755507529796838577775210842897878303564893535133,301049538270257990450396062,3367340786148932443003937242036,6302382017950454944800509812808559382535436213965779385269,279812878904908067903166835543838964664,307095494651093337556958138,51629113455130434364434480832917720737506416773933026497936320,51629113404235101078397832367031916523430853349113018331708360,1904778085318610824877564848991044781526285145702165366497737504275930462895389643,2436488466673677744489529850828,28383405307587178401073114516475731983135682087092467111654939264899922922,70273907763063142193590495257660775091164195251951114840728568233937110378118424115751874970415578111]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 307192571586667306631858316743529184547031095902408340636676338318829010235645064700619683395578173279032006606841062606355427548658543567358480626387893388581657075018310424086169462608448119275634447599151789520195556083921065336099280255639117545586604059118062367170273870162517841583167314384543669220113927750373369038181431593099268276066774739327740586247033157478310482431450900584857207231502030506814382381706703502930988604844392483173909330853068589287816961108834509756626746016258782569817390829099583620943873504289540126519960811333444546988346932804852097259202275677490726011471593027818250602081958988434865032645558568725480619858623003254148646730409021437202160279502963372368035606151694259779582725068766274748823043933938395847551767406297567492335812145267839692978645282669168567307495698206422642637811416783305733376491097297529350892506830545266142649424583557602238695606616394924042535387388683687015884049845631802627828653028927873797738361232966746408053818370230353408470924015510634594901128166368415314887423146513711425191742407563187948035862429004821023831027076656890603749774213778902234468879456425793763398260794265625336373902753718474893428100810351466914753941497882162263091844974057793473166423511651810698762099357209505676572835204164060477637470551222362928439000159126304572855013530778297458407126842268006610792974912862256289421072140409285486151557665802683112675705458894123240873198987394551584056869541116158438952737938216671680672850794439936753402361331859005514970299069312135889491638187720203304460729743040469607752180602690689513138079394986845835567421853890795863443167055169645868403424288521809727793171444451923628762456001131209170337321145545251587666867991845641177711062238907660254423481507733799072632327919440976837779228509436345398558131974747507594617679057414201488369454909629748883736785022960924549691010020218555731598712732806890376112820098082085008220856016410393350637070836615520372741394016223116804933626313890058244335258626206149536435937904237463994674799265089420266136455857144179454447244372297905140634483305560875292792323341160167069945093391199064521456076892766925157044395157899337882385520330209492023616011374541736667204059884583706689522423923642881743662807720402369252757721317427725957412760195442421999100768848774257536559824719376425315750258937597985149954841409732506837390462245810717085837821623980736909005005120871372188747920554742907403791740531638763090265927062880375276489185397057785846578338191704646612035316964719612815342413030758007176824817016774369250511005032082567571091443692586178655794992972308862745669099335241039095393254973241175215798075564029022283296786953372629209224774715598485334676435497631941428997910953448028539336192344656414832240196801993082124061172119740221042128645213209490418550135875089977461955522607105510216802768098067642239358263075705977428037680187381372218326829722275777074282819862729941659303223351083573645772644174394342491121151176830664146702652418888797305550242406816959497588697620346047015321614479171966313396459912430525)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3464771155711325488412245424374479001847617442272029334369548158942216,6302382007352917612109110396346356229864995874349140687882,422939670891748262936169572824483944449745268533582922907422833678,3464721778320771480522722742674678784748314660077230409304519370488848,4576211425201863699,8999583138742941763887330607570495674258647374475436506133,2436557382677474330521583991830,2129510768263911259776335068185,291380788044465580995558436,3783299521305050683868794797170,297431321127621364546649295,6302367047788960582681373555257411065265405932186713210064,85080734083975371739830841334800858321,769324972122243753977886144040567704237762669773995218,769324972122243753977886144040567704237731883448417491,769324972122243753977886144040567704345871051063442644,769324972122243753977886144040567704237771465867017429,769324972122243753977886144040567704237685689464536278,36749337333016076434649,232141209364057107346373850,37487819605291030199515,304677643984509655982718172,769328991564038530459136902805580300244522442811915485,33797732176031713475806,51628990804591831896508487353385472676534788107528904209874143,302267762221753456221338848,305890554319074137398361313,276876482852898336198147298,280504588657459513487670499,379611415068972046080720100,422945496728812486516642376366158464200544242909910176694235577574,15578713042182827142124938488069352,1257893372483076767402978753769,3486192698523052831414101720298,3464749761139316774817793054228321037458394910863715607974049958083819,18337199978859968013561975852252396,28383000808003759968442145440748968705423810843849302913994562654136712429,28383000808003759968442144708660094436365586259660581512632521167989587182,164842852383184686497463024529152031983,83086161735368459522452569527675796720,2823706817505337276010016376501293806886051566180486486220219866046616594987924723,1687995946017542724742188712394883097902324,308311653486127635640925431,696981374102783355931824569079836967976184,301058836456188620181388537,680641837260637130753822843051913214606586,291380788206617160766242043,2387036148129485328607315803391,190000547828824016691798617435973082989436167898687880312377415532385753690022472498232593,85080409377202842645930999019253579126,6302292201000039277501351472779892012063614008832447233399,25962128096456822802569694965972344,10142403234178928956058094315945337,2773053392567967126222205533562,13381971624003563297959823989270695592199372158,422939670205178287275953715498225754972790211484278393430338715008,3464721778320771483520993887149170680708570511645742112887166922407302,14848516578636869330168854129622407,6302379014197564358419933915249373908436182154832365895051,28383000808003759968442144708660023641680583643719239947861772724396342690,769328991653214282017765741370065853187584531665403341,51628794645170639500145899038855365506024480331592441194495438,51628966284663177953067429965960699033174514713256966596345301,51628377776448682067155539271518629678662721051876732146695639,301058541290275639657807321,3464721778320771480522722965927165316775320433194819969744999952956914,70273640715788820283061241686522982432251053812961431365260353800228013364774811972430090114857680383]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 6677635178969274210112810666626026353358613500056769424249687226499079276131319230379426591730039293515524491189760150079722507180674189063564442247745266304980326012485425059998392127800854001539682941828329434396744254404088938231064206098297444079333208686292831937486742154545838310233625994388860749201224660628692086913416564744266300040953997939141004025116793877545615235675314206935644521688144447717694644315299374112838864695098283981509163585943150441390238099521046406513474157655960683069998226033571332721434233310567565540717063871001028569220100842744671723847103697660005630681337730220453018524136683074796030866126185594145137664880626197191482171996524537075491389686766256312294751965777522727874428342576145890574678913982168334679722163163701186434952442457086670195538375591612497857950309529112564571116315538376502177985711853361412123736179646175921350447634535497892878652824987488764281707125156117753411955299591499428462491462070738486828618618972548107865948608976876993033854745898536846858051266310850795287192011123141648120082119144231266437471321367878164343392450904361483033467240075711380435851244452880300017718221806800268670183663972256987974111488513872708535816851645799471412910023735275842111694260209822342626167527157323985962560360829014419680734351123366735996284749818058784163523978128920731786239409982025488607302899182636582566947047935660375321151860830540431025420827423622378502865833445326461989650267058472030197087216656278245190144220431623950215625362746666719420723607243614808569268767818314858818493007693433334975365638301060706857727762709052633547853488121648452348084902476663133339459183655134456276695877304186730255493963882321092331944498616571810037451968981268584032584698330075451099492704362432243919957913765587421180549890302341239522233825729995555869236965737463955806226624353456324756905556933472721887935953444871809669199931037992199913527034853865500546235323801977969432097680997519040773830972243757791485890728730593294420121822469025752850803241387594740411463828087608989923444439061451343339153124173053090979431706595702960856656642155124304751450730589446813276588870562874648144286981723779346954527074346972150264523326392608055525493443009614080607455000787183179555567764694846395660237141830398165083715224787174550485233327970056935021252590654931411894792429551066736865077660255949425049737713574475127832019882129296121103185571384068525327321634420318824373401302216320521572334208791762464955804872080506566340189266461251657370101683125709559782597041175682558492161057898539989200062666034893975649461655360808416873674595898740407751627280381579039784004108187948382810984041540086263799408980033731635691685200788355075295648241752890745972865375634938317007462774613438997806867809919268221136084582147349925852641699093870174988354815412098206150121438292676614590408609973252289232974706977662259363609829922299362763068705914977058408724475679937654940408505492340882356300562066237843118776870528285164062804808856032187159460733423812936867784)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2990994923619346664105025158726,6302367041576151343663227990663224296645685133431631265428,3464762922362603816266242695384363738112744978895006993586001485774486,10304662511008142319449672326233756,10304662544862787635142154567597726,769322778442387607116864193452157186423905811443236647,46773628239752292383868226116718351374027879923498,51628524925950331847997949875538983667257107785917724771368749,6302292201000039277501351066666123250833526738264891080499,3783299521305122719464814526261,35340406017346007363146472737601132111609745781613771471573806857621618489,2545505770750833139860526415675,31731660751601301831486,30505942512520507678364206554201920,6302292208673190509664863737555943300937134937682237210437,6302292201000039277509327408691780970933631907662906277702,769322778442387607117837818443820919303347080831188807,769324972122243753977886144040567704237685687853530956,422944290936777067011759590044054944232897487894367869905174544214,304684728399037254392528747,6302307178469086269879699341357471528203484268396054593389,1531978881332805410795323654980312799739052878231290980528231723313519197950899737226535780218,769331915280909800077863626208320287061042765722042236,769322778442387607117837818447447696708147772826861437,6302361055265444847175905747836976894586102369585347182465,6302292207577064270775656721911887599253718486414007746434,93912497986343528045373465428180193457166647312260,6302382017950231763119964715541716944581311492151359848325,769322779379051575886824176807432047951703316771389318,232516083162843569737745134024535410107072590142874211940518812109363551158151,5068892913094525453697267332799158666925547464750968247646692985552779,19064343255906102722836430788936030714027431195820486802601049711605141409090803384249,3464759634769139869015571440508034208137026949164080245430145191788483,28383310908281733998124888170203677941363569076444221601568202388015431631,84415795418963152478354731942804242385,221259253475963364070375378,3464721778320771480522722742674679451472049633557168387701439751733204,2379065194834043085583503794073934994489191616764027666999597059850589733617713129,15879764013819010938245989086442652048254222314,277153449228913363789198435318715564013,8578251940937175422973005115334356240768018674240113761094199428774774906435765467773371947991031,19428593673200414828796118538838331141565515034123851816378160143707493622753501921278,422939670205172299868496428549155530997069296253044922843686780927]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 22471078989511609733734240204578119428552994282010680848443080741153137264613861817514929286699517370158757659950184645565282685930330668478623266885062825995531106391585399180856647529444987778547644218752505179429849912508965622244167582043749141855487751704591173587592882868773633946180797067928200903430866946365879288316885660343829664443146942680377791225963335085615329139051122305628814624213026267967089331791964995592763638543649602602159632976479813565755362709644072603695152834113484474326232281199719766869441459928698558073927206202170436827742007063199504739423460524939673639746923589238229480273166784006926148507199793244118518190014079634898679179596948398336352660688749756368557687879209790050330197335926239638783044671177206917192137359270278751876767798393610828099493737843543124945028319178427047082008523055563018710954044723610825235636781632156884525706368080085650211422992063474006815762196508467725693383459791640639459598215721163348929087368709257571240926001029841897940436050670033238276511264305786902947619000501709787596254366379229146448820134763511016770687207938318550644695397580323232527583271459597976835657091521511685281263540208938391653450164007044452062862037208857074358479876615996104082646729487068766773724133103235357993518471138999384554632122520458610793864998191093081449903009235728495681272625508301177168186294892720285108659328129649716428167941278225973410506568101814999787931064333080686921232686507123986425516818438987214379625961578763474777532073973490274416255774410931966214010174836427819070919972360630740896138219069117029911871351430969663020941013896416716870854011778921377349214531266432186518024108165616453870771993085717134693571227634402515805146667751052136105370232886275923209858832332015306061443234592910274005538438217604583674356766909259283146255257187260211560592824722241009564404839008483705524257156202486632099214983888234819856935241392208058410150514682717123376416618796124983530847317682989771865516002917215716401157028776407841029586987880426160971505519771588773335636540369791484613088792073753630038429089372247351773308281030213446563781442233543229255801293204977522152206079425406023884374256749804832895134261017162167483946074067748993361317975073348381547165211049402362058298644727704974130006582613625843701385141026503786588098993143538612925565411939297480932122609088767274886693980388846911958506998874524311976981641737155156275999043791370448603986438415477392990833957791389619937231999919974648629913001872703292512492495071177635194232364878429442286701275465797608037924331681260553664518817473068804031859484495104753724473260923707465447444487039374772133032063495870799785153387696951303103696069954763128141245333491874629836563545856523198862649067465974822683982510852020803385345453816859559377452801221891057372424913624510311798809023848027610590794364840582333439312236218929978070554357374281979135824)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6302343096333325314149817115175346321459298107869044686905,62684914223052822809578918314769227430598891651602186886994236018123391081336134615423129946320490942262588031044,1812561849104189969186604662884,2990990087325772395229620814029,423142632894703492829921486,422939670205172299868496428558460208186355567824861264558698021240,6302322144247012275083208944491674192308386860314538557819,6302361055265444836284875028340438924788866026836990378439,422944290936768083161194916983816746182230780902646044887832871368,51628966353517443358626213489516279400429300381176103882211785,3464769509001564711836192133681442237385685581878116628025676288770550,20527878483044863646729603318104570,15603845734102563332558641050576210239026233973334121333013591036049286905812540342783]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 261462594435113221560957363648633000105122530471245756820682899273482684010975167652149236994663153266684509326837101237352941951626054234697700253138036098543732840254354091770840567192948483228737904527528371931841367788758128440678697224586146904228261421489373357258962588646331502835488854586950866205888587044272309180614769745203216076437623209469160215209366674610720891354911791101432963173630619323965806861464773212321756764947835736659127086787991784994816889417934084274420260848969951130882263356498281943417604678113331511775493571233723332853724357871343642470523396748308950799382722841453847461467990133661866348391003073761605351184831449164593389511435425828376813988656586825606440735488271965649625554713941171672396676466323284714604527316158350917306791994089935432910565821525978080888139645900422485544874707590139813836793199228161410949031139651924262457743060686916296151048299413049224261826849193750955555293269989776744981460158572859686263089832859325489987810029197395740109513833583845519568756060034771623982164402689416402401297919248503642193916440287984742143551630233337726816974930060845306363837292990230665437207321639893138582321626833878654983627330352138210472677337543438942643649682373065263332523789372246860997762525528073211582530793265700549147523106294457492610350961032432031488807722276112447872108536798400758622138411188671339756956785821301183977090069190530035254028530391374469043407739430281232206509288669117979797297362556938217657888699736454479678332000972004336236313912046532310780818712782446504917346674333602554900774113473137372742397483991912956595904621095205148369272457248870727572543766182132390936266445231027238244350722989350562471752414985413315819530196584168607485040479500540080793213057886149331799887169170232841596407588561325985578125156760823279014579882537419794219631521451353656605934051590115065558272145363029237977038030852658050827528504348588579374578066925138383961143388510647234859189843562415385427902324165536827600953968398815583915721225382951148794291618591050964425317935926535912739018246828002553228589326300547702798829021213732432068490105261406640582617032819470444307346410716402671497494155621812563015728508237623168247369084078132232375818071902104800247498815706799977540131811115867435799803776807040465192019081460148915185274855530724128141890584018633238872942290794370680671104925561635560433498132613875990474249148053970828539138164221660355363925884535565880895778714376668757103808217948606040275442304726243223081180132349556210695432845671274937753230744709404122966664839075032080392113874479474660094073136728838963830716651188292704741214301689445586517683779093358310068916219686589972069001688469003030098846112027901903055189678834306844968413395305607815548659457)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [35340406017346007363146474565013565469969213936350184775859583655878083122,422943688334938625027275314672625348723289126039822437043502596665,769331183504082621616806033732963735936140870537200191,301056327482821820817916480,6302382015757979307123610338236192117933552935774681580146,769326433623902865610743279356893822303195097512297075,51628990822562457322724943632706382762113489384496644947722871,6302292201000039277509327408721491531433146554998590816889,6302292201000128496825005345010163893992064920115203031675,6302292209038922752698837358748886117410980335089270145660,43204940484966876809023267388385051263,51628868204948562625399819350399587531648191921471125135311490,6302379015660493276112644995741006092612942776172314641064,422943688334938625027275314672626078939554877661332262309982388906,51629088884306447313395422287595121159804007880994414524646074,6302343101084633057398511354447325963684247685206541353660,6302292201000039277501351067062320883213572262177629029055,51628377710593052645995889634395667936433880309747803334394603,6302367047789362170338128892211142205312448726373839946539,3464749759933990641988319424671481560612963773004815392609098056090416,6302322144247146155791607699284038814394924284932374414129,84416120086082913803342902408424964915,28383000808003759968442145440748974151271234182353109343460471009086554932,769322778442387607116864163741597128658074837116011317,5709682305021128614982271691762444252172272438,25962128094038380723412692691305271,6302352075799385086108376385546824649859398348733012001593,769330087377854624769088904345381431365065549565674315,769333375756538617971183458114545839953305444312957776,6302379021506499825436256749705205387594856115930855129939,3109815400085126236027799716693,769333375756538617971183339257794220851649557180466006,422944692671216286165312829023088113150635880553732180031883199355,6302292208673190498774498686940667590119462326115300033423,6302367041576151343663227990613700645426216159823233041298,28383000808003759968442144709775148023862986894249306055427196255547966362,422943688457634050729441398042186138462802345114815301968580592540,422944692671216286165312829023088113150660059955622231348964246447,575682484962743433557990386216721864809633490383912598830692982023806426775756141626741719609166785168383]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 51830242623217459453662391653331987227323562540126452372682673436329710104647104328144750984669815062119281791785519312261986758604689242672496446666246738050652371925000054942425973352901529252239310116140090960725471420823827827820134210538004841360366186943325223309981566526990632263787849525287511028388365112522139070860431920720403852733896422668918444540230322794328745739112280846415115038109142164340707669029737825059015987889737485370165475175136091454234780725604209520327639170309722097620179150712051676809745830001675192670235385203990714915018251424883394701524278547773480143230923056074113346356430095179665027982243054437757403954209370652787681377371077490289290386028115777063935752866243727422882093075758930300218637124264395997219542663978627806331473363695072201648666459373991085288924748460967411200313053117747497840711812269448342875420865439524192096034431839904711945323236923571958069266528726567592789699701075195062318700899020827040921818674904242811746465576899384407648024472333795775049269979653479391998759404050229817396282651697813390713262921606272361759525089926770883628508780512165140144279124677249881661963134976890650644595160220698297452122724075116169390450851569836133927565730501884617807043490136186319623392215734539194201097457946651463875026926118150163995316385473705733637029138832099575134205829817816613872466521012301292480015110902207110952630169643571918935359107816084441417890548102554772163178364294008203517829003640367176010885786691871589821367726734468031418380947261961480996734840527785908287660902518358231433952379857044288306647501332728475721596121276601838536624727760121425637979371323539689478510145399459589059179611336972869989943135413287690418945559141634407379585342249406020789261477458368981880016872502569685891481436755160626692428749808652706082824795141181741602346139816996012794485184827796021295666316051929563683856333544919806541306121776032370694665607378886177099502764816045572714754106676386012651792505868790181783092647408753191485438504437079506469508612241402085192519023364531341987279758804816194174426337087250253895632468688359324566963586050824601496175311389076594851429547833855471374236458858445763221598832585942243221923057916203295846607386144765428473688442459282546874074274290855946995182865228503881352550560981408544830330569785817271938762941512574388513785337594348326953631429443121513218406692568384063676611661591689303419024519842220737869648773315970464822001754713257133004126889261462849287302927819199080595045765123388047100630270854357484787338388609552574423351340969941766768772725148047913385359203940773771988372981190228097517681505393772604659711631329209357601024646027842426012863898096903335869334491062625229159429370454190228564640367047367415837499230382751988842325827375576480053137729583425466636764699879108746897968508075284859637144016932186348462381250082701690833300603389022561207135175497245451511822139079538057670620077)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6302367043769831216152282606791460906579354815924737950735,51628500406026427874075761510902339055253536778049891150873621,6302292201000039277501351067062320883213410106200885576788,6302292201000039277501351067062320883213410114998857647234,19489302076080480957100063081004548816042683346372472096209204465480670061221813142734,28383000808003759968442144708392414708604272866195861162011946257181066447,267199763003076360249197777,769322778442387607116864143928505967189136975854322898,51628794645162600973520747654696297510185979031543709053895892,422943688751873194575602844976494127337027813943117452142798193882,51628794645162600973515301807597566701390735549012872378205404,51628377710592321761340079902028850740188825037924160136037601,422943688751873194575602839530646055020863200579142756302784709859,3464721778320771483520994288638815481440892374754488603730877816784103,159656362607251300000563716759588871525271323437784412190015386085395064753966075940914420,3464721778320845049293632156255402335368846155026111269126825013691638,28383081740501112531778009095401908071172501886989354778162745319605159161,2075226752675325388792254740002548348011488517167296753735399727351027142658508031,70159126455017872998844341213748784133522611553543,276875449727126210991506696,696981374102783342633197795423546388792585,253228319048638126180440218127293564174,6302307178469086269879699341357461850154622183203161785647,769334107533365796432240931735569361485572249620858160,36749301304219056882993,232516414514100995055374025575606517317906520266048030192967672156627093701945,19959792747151953893161249061422395,769324241371305299827944566227585021716399394294875452,20642761730839507592958493588181004183375843220501195214684096333817086043032234640702,28383351376176920043940452935954432154058501455183571881410726927730492743,6302382012469823804809623869544741260145081272591611217224,6302385010374834339713118158994013990011512788354501723465,422945496483628177448306888164798411553162278584582500214388311370,6302367043769831216138325226028161314598491446981583717707,307100217990371321048614221,307104350277328781467862350,299841940706200692461290832,769328991653214282017765741370065853187498753651918161,304685909207006681148966228,85080734143383199721572292067683255637,1399406599271615392052491995259055976760663,297423793991242603572086104,422939670744652637717550331571510573986168865508272546913889568089,2337507670653596717378963686747,3464754694840503849059746784520225102108116657132556468313315121317215,93911471977830518446981879780388597024707388392801,11882650236721534887556289583816914996433881997183818484863209736047660514141740147264469135279461,110354346587033774409510710776866018016647541671272,769322778442387607116864193452158219747818713839322474,2377066135566849734131819431324,51628770125233947119299013921306122373604297207410979952149932,93912185775905431217858786289316649045769063777732,93912185775905431217858786289316865339497456616905,51628377773450776565955247396075829182689580658482375573128650,769333376871750106457505531776165950240897036597872076,769328625876217292536699177282088040505788266150381032,769331914968699361981036111529181424255342653306324478,2377066135566849782510332823039]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 4213085129561321290923063821131159940251863391208673766269818562381336371649145793133221326164300201892984326797492428317463416245878389552204435580515271638203364621280536597159942365718541311051196250505095699531841313263163558207044151744462626504603972429616967251888972136575792130432800117861997841407458694749466510222216638381271705805284965633175486977742428157881325075928334556209877736389385985639455359390505685364534110627579870357306506188335737951283312470249924218714554385629351711107315358793901546250808207561978234591165450417465793801268522441553876872477528381568475387920157213719449982342940595931857636165225060463909214336296326891701846303786488357431095517596297156009352190697977029759000775401386868639340533748248228929240498228027259846818109519004359002645984800627410519674940985306465814969534756367188497453691239039691392789154703043587185139618593222948212739302316270018878204777505417803431173897064778464686410180896343243098105865245122870889524007530518082813871741964708147036535476010739532208581752270029294875879446222858027758664183812195757296646444729471351013752187623133983437077734223258066837276642511799309272135188446516970341066169876894072906686921212673302773241310793140893550261123164781002142627577261332950358908360165952105896716661883326678147984470273748713580317500902544358433241744963277918455041265718393079743023899054097308303755843231257752156181471993858123589957516948415877428375020911847426835774779276520307493572354070790457291950504879991925471153639684374412791676374005034613149542646163035414225512000148581332446398704630032465799376595584624619288620888814706740669867959306247967145227661019338592340809718659022622140735016104584491759116742268918553779883778760225652856093292259141475451845295294470551311374450168141021882524049825570130492828872742569689121260887121111523862569919870941167971838687139072735944731716555408742180767654996282883661436248677486247942323181206933097994815363097616723010998746758116678848888973353282688641104207785598755183198827613804374234642488528195576249890462910289936446545441638413420827457698894930621035979490944504305932115181583194980265455727248152595115418433948422191852224087778076735417155748246110449374267954011129380584526191462989298736124737705186824010037435372364327820046488015157500534035607653168320554667318545460631836526673767447694267134662948825309165570072801735195803265142537216169680512136327691475424938193082451374594304767322000551141945695866364214947858172858446453979012243341179813386194879620924566078597017326309886704044914094561922102918205541605375990321983385997124801996969929427257243538102876023699371868575285950917593264311154919532449609617955426836534596341964467536284210360902281336422256785286160974387744070573384583025939180655285793150754532239178326345786376002454651045621972748060744159029505747401347706978696954263035441584313557156612409878919496984889808901349032452676170536608126361299714890298556765)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28383000808003759968442144708570869671518211853273376841500553883560461889,102811264798344451308872903749420445673442417918975941953818938950919178636796635852241736367940093516,11463889865222830959211277623207598759127303952,93911471977830518446882830069397701044302173194001,769322778442387607116864242969758757839116807408207639,2416734624242149627904492619545,1047147903898273548499646374144448689762517786082598364628865684608303355493241519613712058159,93912765595280593014060480726873271478673638442970,769331914254901287068265195008591238710743878390269916,51629113476082521837210305068285687063693184093164716122458078,93911873592716509277549998495613373582309300914143,6302382007352917612109110396346356228093261680781171116000,6302382010642723576465450124523292781000130607440599468003,6302382007352917612109111370020899348338812676397017090021,625343360895537371696078753366037958727040725072477768138441902073,21238985376377252494100187942315661300831964622761106936013070960591914053860870504964099333348895721204914776430131358746623]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 53022568555011415191447154616067090150384774184234432260308665268870898557554121911604207071894542489054704829510764569497004298904905796386185721538471737617662937589583761950107774602373966311393893065709610352685812283206832350203119761407180209985477231556634704038690264135214369048736571421094603646900544952336795973050888265778340795687390731487491520214054008453684920727850554868144597921553813592733183841227339975543347181922965679584392817606110420112406163456997418610532771902878810848033811581068359637586610129949284815503772954011428025168180957434602834049802133395949258332546224346924877620949847073244190912730636526473391613050706257099390929453857048806217305098587759212478055719805903825715427797945044565498226054945451988855595623616797223278029472479724333783561190927914462952533504948361381855744642855584943495794949944337248165940587738304643184419170504847050317759431940106969442896533525469254859016139277240374721546815591445099557829951791355663899078551544089876489748358305519986767411527479892898692121904075368250874690135088967536053236353572353136596718909510458045870830003547138992352730038918450738878445587290492685975937958695376229159514102249468068423259356700187707000013648176265507527765314883971199242482331364914464041538435557830176977532679517209260213495236883784311248621703158289424446652815611648057829009258669373581472254675156651873480871877681227079697683648545234153889357738097750509823442382170303082703046802042320734422439589860488429023348212719603257586112925941412799005747403594877247576318180977001061258755256842735689180551011834124248087517201899274502658947413178843349142193735863507389873950362851936877209941287027971444951238619200950059257584495616748542106311847178384074753175372241203138162999587913251892623179514538840193015533187032455910302241774037378040556436163053596741209309039555278740483822289973355000201398182050960969952690678684933514940835089235795215643878143119956323517492635952021128208701148394546778530367128747115380730754971452975925024101141374717472131481891835005172385053159957933545724873454970725085604985524379491733063845346862685347529918371129776515800227176232009841184176112033700617905712752220690221241355014680009422372809522028554097642970250651087592703001231264290625907804771107484173022229936773244595072274447831061855720365271602392928193233068993280602509733656803716582849218557945983081386000666345970533008413161567847598934602621731707590573332164362581102906745603672001520212875044497919709080698723211036317337111303156480369536774285973549282655426308205330181106277610450821486592570456050315265060911987677881217125476965988319730827655042544924762036211389955067683982919769132935111146908246083999937223895413771282020263043901901322367883477926788050737604514872363239211324517232877963710552176594314527071575486385576641252)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6302328132384863487068233758632192207329846270018507261995,6302382017584856353787238986109652491858517377425169729580,217629966953473944232970286,6302382017585882362294931185690733460509887151599158315056,3464767858876275779884369650973647968709696840907769824938815508465720,25962128094038380723412692422674490,25680714168521618999356,422943085855867453608088069805736734210225108149104342502800115778,3763492480381408793662777608260,769322778442387607116864143928507738923244781916932166,1383075040069301583723631942694558108371022,769322778442387607116864143928505966954923404267636822,422939670205172299868987137538213737549787238749286676170508879963,422943085929427239569561521137107527491407343167139155976547223646,2387028893689268060276178307197,6302352075799385075218011334931548939041725737166074824946,93912854934395602039668534375497244488381391718643,769331914254901287068265254429713123670382545403660776,168831915257435096656350982035706890733,51628377779437087272462625748307836665893466664179117250071023,6302292201000039277501351472760080136469639228865744488944,93912854934395602039668534375497244488381391718897,28383405292779245230577622512523452008881941826403856369807491090338826749,51628990840523216631384391718586174157900951044413852344404478,51628990819569301032720172736855497864039199052543589157718527]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 25514301100647516630921952045233281938536351505355345195765076507317107720042175156417722753625661917989162481061007977358522873342775238873507431449181717548551902325423346266682750734026771394905357907704524273305063424693023763101860736799443034046012376296569950713336303253592320062106603338575954495675913797735107932540172360886903471272372448437422419287166619935977962232381173792521660793837285974391083080013716176867900483408174854783267690763907234928767925595791284224301396622705807525196860249311197278608180444982532174102234226706405387980420253392688984967495628126486944514540161711206716982902464112777681621904257006702198237350808274897010202397002251393220935971569493318569320487612835758523470327521511286254464250434739506916785594609166893945226683141319651783502746569045963413390558800022680639808840549480721179049962962981865859103155139304329819651232793249020906801157949292087390085394465654443637044377110885600890686519220664975716530098392606825768798914013183015156226450389736735786099878497909701103610120813124818221121268763745106813395021255839946352633883660015756686180043017015455558957031400462074468738426934710915738367357198743671025568515477824187159204334220491567541080634337105222444119437537766948701966821056551894184395682933715928718951721814402256206544347227966308356476408222496008256284887232874255920875163922390479842354587310926753969179531232387488657400116175261276273581803123188868622427154113755241174875405987355500833501555586889973184930813377962552764927550025219120286135151105621319696587784403265829822579276077994416498648351243125390525364321187251582785551382142837456763231316741025862487189007134032077097096402311575923149423955969473069253269979409731713256881544016303765492040962871877147061901754632495905491927147736323230085561870840613517283895380793988385414607125459688427339091705037076629677796426163293951841363046563713986707930253909917070081608458675084448478480429045321318321869302393234591387791075592359381525236249439439343668687569606738343306870806974130604234817232574954850435371205542959754399794058998346404782604783599307949214459623429680813398307736752906562195732958002799876599449456711057571162772769708325689503732322960946177126039761755320359825101528294767447842647142750916087547791495124313596756777370121661754288270136368364720626165996943770693131658830472829990436406866781286159726285232810454856629609629360360303928993276267570965714420119027841074130850953578450508727978461424086714011919397452283568900192621136343236761092629457589958677979094767232496809743558380617626866943015723359405369134836147780925757186442152225348397810524666717399566156211743403505467236515262891607973623995988578877376932459607689577040788534904340649565850295268162807387911394422104978483778835839638976785368536242124179762421390216177203934137209)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93912587189319004769075348441127090291781590600239,85080734083962077393206224299293133362,28383297429954910101122394154961724739785670357941286870911686539652385339,51629064364377793369954368888422351296949763786094684306426440,2198811231504868485607339903562,422939670401349690589835962269087795154371317512109887396085254734,3464721778320771483520994422443286672462401662536673509499570035640917,51628377710592321761356410132003069718724459200512307762580054,5709682305021128614982271691726413256130054743,276871021986051799087106719,769322778442387607116864153838072829878312716660067090,28383000808003759993003984481466109210120123375696153197027999471933606679,769322779200716395689354738430869548557496944745007896,93912052020456169005475192443015529644834514291481,51628721121309120361260435100557204799252114349537237300169498,769327529973170974904607791360897472669297449945549595,93911471977830518446962072739759670520395269950236,769322778442387607117513359319746858345454835797871389,769331914656516173059095802741387720241167908375644958,93912587238340933740430589300254073205510657821471,769334107176553867938352170780614388011751859396299552,93912765595280593014060466217991737892170955508513,93912854956173673522608596037153219364014557252386,93912765731414807917175968232624153894935367797539,769328260813192621150189385776712030517299451570440996,93911471977830518446962079995086286419122904648485,769327530151576947791777548222943454644961447018515238,93911471977830518446962072739760265127489625672487,93912854934395602039668534375497244488381391719208,51628672045519331791625948816311310243472212640951392013667113,422942081396894366036999772706545323573333065143576427785268513579,93912854956173673522608596037153219364014557252396,51628672045519331702406633139267437690151046568487375865137965,93912765731414807917175968232624153894935367797550,6302307178469086269880364117674066773827918149137724623663,6302292204288685586781789932210764803570713294705668672304,769325337720714978550230485840903724860666693681433393,51628917268765364406523099263463327214743704879001947082083123,51628917268765364495900308617376795779588219150849912937401140,769334106819752855065738410656247679593947221376387893,422944090265725865950415328193550711026386692612738839967664720694,51628377737532912326910973289887817598171987472298505070201655,422942483131405431515319476862519867985628316978348616287486495544,769322778442387607117837877873405581030923047640779577,769327529750130855812077149853047805980500385137445690,6302292201000039277509327976668574515970770955931546307387,51628377737532912326916423125238542268237205499995378802772796,51628500406018754722859942852472802173583029443247328021728061,422945898414307653450754094735333371285684821138592883551243619134,769331914656488943823602148739731285753538065517005631,93911873565487273783895996839178885952466442275648,422943688334938624296390680638971353039032359953255017369128160065,51628917268765364495900308617376795779588219150849912937401154,51628500406018754812073812682336754867035087261883207878200131,6302316157935146030947893561113678981784968897280511068996,51628917259783339291616340846237649785396462519405421872302917,51628573965804716285519698205057630740884063543856337977101126,6302292201000039277506004338712222202155338621077238860615,769322778442387607116864203355678533958803318994389832,6302292201000039277507334053545258727554463333574478416713,769334106507357283422642441102629168502177983379032962,232513542619166801661478055450615596236316272750817245507517980614694769019843,769334106507357283422642559956962494053489330837801980,939942866497811466010399676853640496774816524976704511]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 735625971267194922422125028896658862120857082979781943295631731449877525702824629955090532134224251150967563409144308050333934002229836051309339028605018746838925385190191974959648397520882670999110539723872473741164470723925326376978093981165832169088252493399701500046978493585694607232159014880863861325851852605015783597066743291002946816523007358222952191667454938639969821549508478496086956759819827454825582623185340695667640184701910984348215046696537612256697868290611328448391958567693100606464690028818468060471494415992097817891693263420306745936455089533118604507704099398717713647890738713411274241766450328074607554163104975109673205495022615100388912726410623966436525070116181672172592926603895214052500900627534741097726824683151980784534942846555204224413674948726501471304529242607246778391257425153269858655316879415141876215658982048041926523695732517682408989996049893197379965838978349295096420854849136109371196840328285027487567947039799011865229724210644317177689979318285531142432677258231706599742671148388907581608861713505849859150274563933466237528123885106914318943153185436304248960932764845243985269719353043236868515784270603678530504467955500404030774430174543088286656392626352204422020959406084000366798377130524191601144161150919296314310651910398708041184407321858398565437781149764328692608864232040064627079583507866965235049077802093705246202442996180921987453759518152073079976492443875717955791125521366071379976366397532817789406121259679709991694206835289213095713388266248269992860967101804778296478683659035519778563280935238056519187077142717847915960397556794526967862781254360859066130800827591917823483063032650169663986921098526120903348574719945352165534186836117727196113096797735926941357212384459653888076699495723996232959248319826769395455280164467431070876594967023203756745099992799461848401379895594978681193082249671841733514845511902944635187468256289605144184077472351078713339588272273261822195219719549998192201830758451008411529514058088590707926218947038220587795603490043678697088394039657757092558927653313341389602415175078188944527441109156138875106970636890074276300094791915031161595921334248681306898973860708189953798979361486094993779924304662557320945445526726678400695401014744465243646458570227456078415294069080677531545082868216569763513895576422893981989971968921881374711446207971168635990428807316978770431777248847365206399445543916284865816048180690482385391892579287993263185310573043578027402703879722641020952353572339712534481210010533887415485324833284457894314958035304856384980778038096423410789231630764734469244550502742347771929321039975830094011932160934926958514002722977504834777531626008064161381339344215317020629408839021060355693627640846250547283881581053361980438884713190377612283268259374937530332242033716974155426052803515591977234704691560504676227472080910204348102362894408252197505696553406801835298959519418161526931038873611288956638228134852998867986685746674596496335331092607128773807022041516452978588161877002046484)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3464757986854052848845392341081608193510155944266538644179692746460208,93912854798261387136553032361160787170672801762387,769324606746714632553674236005550280935719336305511508,1328616569487384284585354351132468401589337,422942483425764313999311679872573437976624106442367764889225940058,93912765595280593014060466217991737905367242525793,51628917304680669590421678493941625685390798071000778035973223,51628377710592321761356410131596975761839117983725306055216240,297422760919493896913407108,769324606746714632553674117148792019348764501944323243,1556484491577647323426564348941948940320028969046115883073167037164570885248607303562574154935,28383000808003759968478066958742024623730433545275067326525883054080117965,422939670205172300234496389453756151672487446398354976818477682095,6302385000508627710390565569800745593791914628299017702859,6302385000508270865798286877492876699143309450022122442219,769334106507357283422642441100205856626689712862809580,6302385000508270865798286877492926272038015524521666432508,209388686248229964216101941574271347905079504622065901917034030402407674432586800065433087]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 12791557080292001899092261256235133672443010191817502996742909807208076599758238763176721258737471695907609747178269619839195567478478349070075033919224389324743961307437944172370871953269001179549824088799328046298873196708236947780412075261969318013433689704885455455850831569087274648925109257872535699336051255081356655722690358920874168843615805183657972844223016214385171454242348384150325977692661693420692815922771840638263927115071389521615765695258377512029748156840587273141082503379534959385475821746643439575247237382746513561729280744326632550456349434277522293420123854534038420407766037377430069269773051432164924828589836428251432990417374668479324280291250715710991971960556457655490211777605831144396704243965382184749159171676321275912546828392855889498300590770286184153514727834985484614218128556500216179906833927699403593864312410119393655843309875547878667828118659106470675406499511986856763674285359974115928958235067499252660881400808836604035270713665677344063432784023531974344680494864192893721216966540455765000718553763309662659026456960948367467294777890997507205089118437250585516828132004611368824124710072944610904201185018086155182483822978387497102230609187605176935067428263983564604709929755444991249425980768677781380617193896413606540708965072693335336711575959218951190956047121131410065606533049594696307701144897099737640765182698810738612274281821492859678408561327903198730665367688196130776590522521230801199430270053525031740211792265469039378822125937892503890835403377320779217817329224114055678826004124714687181300708427539223921996643475161840153415527223905348934790741893939416187585100479088969928647302977769828924504364166537983590175256828335678889448755295406227213051055368098994199744000982740527941150877263549215805181994000165452404167980472637405043280670829540629375853603758787114958811357208629818435577465629684580033029123053978771911474030321244315357419930169092712799030995056343929750658427503550051528676024007007946840935156566453987842018272032484848530915110488803563719130658861800450018989359513772593158567205472102720379051381633861194327879686943159255162721169928757730814006178333543001654200607435491457039100583760658125825742756065956869305135349018872378131515482479892349843833927077167942567782355262366333522689808824981762001248728774354402245915617985145962889458661870932337591827035290748167771286745668715900846487323900340581573994116975827967449651158467463384505915552933074738604116345193998314834341387661564929991870047414988372554130897616061697628955034071929147760986953026417991523833863919615796664099217295845832261476299246021552733472628218336460122744321819089640741343659240417844490869491004589008350732400278910554507979977018782297467814585009501257115757878316216970708187515885750536141957256105040408503547046624635015080930763218736)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93911471977830518446882830063493896277182532308671,422944693161725619875134710828525871398936097851898269171434409672,6302292208673190498773833910564641545446596490613277085385,6302307178470022933847138856311309803351679258611634425547,36750094003724708794060,51628377770457621212701550242603996270843644636286068519620301,19064343255906102722836430788886886090801058591082343672151874173064655695122119413456,51628917244805870423046267611626830061814391668135827042750161,6302304185313733016190522860210924448978750144615885852370,10385851542738455350479259406716629,11463802731668764458848001716735079365624483542,3109858921414632362676747095767,769333010381129285245453788337795705470272220754300632,1219712916790592719588765359181603856699101,6302292201000039277509327408691780971523981761217140379358,51628377773457718966357846450388453276670065270601440168267488,93912810196770990075306749289428535522416643034851,422944090069473636479350289304600036438229079530931067941228400356,769324241371305299827944566227585612012209753000529637,232516745528293256806762677630890883807641130981401025282212286047146631745257,769333375756538617971183458114545840692016729480777451,28337333719231024778989,769322778442387607116864143880141998392751297055936238,696982703330798934585419044165379387543281,3464731658781135730508478307149479545226336534857525965373450562588403,769322778442387607117351040607288059152624153827495676,769322778442387607116864233066239476213322822217649924,51628500406018754722854493681330407393233980196415852367859461,28383000808003759968442144708660094436365586259658163070625412965270310665,51629064364377793369954364899764461603605495161080264646414091,422945697620599931858911443501764867263870480359065479146592554773,6302292201000039277501351067062320887936010802641312468759,6302316159763450357972664621214647885292700347282685710110,159656362607251300000563716759589214816258253573508374993254119752158900241362984175619881,422944090069542479052296701858522267700856912988070072763622379315,51629064364377793369954364899845918072704519228516266671132508,51629137924163754932619566100421764818446308986680912479801342,769333375756538617971264607574509956734661137123266559]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 21559986281542511016902282548070096281007778888658890801088866893101839637418776108156601020892476970426151298137209034542198690398937493946983633299237375691734700257497062874984168952104901326230032009675564257734357143164231011660786314604152437034311718092288821828242961451677274853362164415300219315047209657665694668593966098531938065086682913015609423496814508371962050858228796986596139051121288618940931046150105524378299676146769207250226335661439133912691546967257335160408308469242946844379501975811041864826448025481163569289315168687959429474294131592323182917633622705995514110870129402401394580906982296493335816497169989859736174964832832474252445878375461406641490914143556016404343131901100092069628771576288084427790866145276527446357570104029100221056315627176546793056178486165455278776005974378152932824948849391347870781296772325541255588729793123030376457343969468291895089690999356432742936781632386585966081449038741767296580046587506686247160222202976846417232040933419111503656037387210582662437436175472327337059261498780047264286447287153627414418614284816119585469353059004845016619568896592647691150978151297074377615907964459169175425123171460305967376964540716171437572515449157139900314705407708259831782710351791085702720005756203484579380392411144463628831619729652917636563386717940573227055785946430697899396663017869905394122739999981705630371886952956642735814793451259071660848067412218149714384324356382562646522127926305118240883862024240686552677887982454713747938604927541247925286558949360174836276557591064643423509138576218075755210356830062505112115716593483366446715637761982827231137332810360846292563539961739314732433725629438471961798066689069383352788623816942632751750118272124198270910266501350515670996236927388045159674695247661172765477033453351424744670116221087420152353987694956558701212063595076422165702990222589877741002792637545855908294132865693715044099030316503061435691226421408622533198724510797340384719861738945314644667453214818512136216319859263130454523657573865303848006507178450026485809627007854213699877130663706300160907851914380626097408133420790391015764415717137954578627694779902237205043294473044318415488047500311169219687068760193600763784722049629482147849034817590292293284999177838826167248961177120902811477884183581261611041963095627864661618023007586191963572692977862893398247504954079949631499463713070807985717983074112957930224036781680894669873004532885168466125439215739859176433375094097831400031239077317083050096090670023736358156817741516587569918102977025230538780307612149999249400622509316906368026315757138234109620362634595626668578704420739272821521398302458460134799538171282102167944033842576890325651531372324460534629125461008373729909491608614414202193183379845482292372865946020705437970665241345441343123480573038100328635922668583212729064326943426500225077336918212548017320227997816657462992432496381005)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [93911695159511063544149687012396184357321351385091,51628377710592321761356410131597094660902698068047644759183495,3464757987456703688232568993696785424913656040765812389239898638667912,6302292201000039277501351066785022314413611060602521014535,6302292201000039277507334053545258727554625463161063756051,3464721778320771480527108050723870060149736066749390634018502954209559,6302292201000039277501351066785022314413484944417912803665,51628917244805870423046266946444984125202871979761225247773016,6302292208674037959760479303025923355770689084362555937113,422939670891787175417352727438334421841611281589356337513333281114,6302355068954738328906522552924237069873130328508377354589,296213834991799473751576927,769333011496340773731775980840448889852860345588404578,769324241371305299827944566227585169380450364797768035,769333010381129285245453788336581909854469264950710629,769322778442387607116864163741591224853294520113844633,422941278050567662243938865782705644310081201548432650063741997477,769322778442387607116864163741591224853294521993417138,769322778442387607116864163741592406291620557994873295,769322778442387607116864163741591225429783862941340154,6302304185313733016190521886556228268784635663742936568316,70272906270594309401060172570552923479542610120213181935316948058951780668092130294416248032338399743]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1002467553157406210199630932607530721121034818912683083725914358657340717533845645233942627219928845360789574320184255104090809446478207805840291477286471644610550071531781039264792420371677710822648480772402741994273995419489756414069852341085648423939306082375680008517865521341794463789942783876077802393965739962477029259238498078765973567132422845470893748486574190251730143258931774466870832225675495174247817922057730622194764905378575861244920696060266738170139863213950435798918473999880146647088179036068509987387235828793680869062490356262062838864757206221069618906018537424466483316352129193543106428777147686142664788783728299277634177296813276901454951357571853995968650869601183541093420726254248042517851042148559678402240145914579930839528095399493530977099300806536720242199776607019895378293524843115681358708249366424753066794553080104276563647082677263785022398653667776370707888439830830840485574939700421402762808535800034495081108663853201292105444117643476984595915641693600311364024775573008988444349344890776774433412403546520476935349165540342577689430437139933078889936309361821857587866098646557482506487582074520633122942093637239137160381880830611002249052087938222199757042141954883775994624182733022800977574910230384590046596459826964213040093678124862168689063694143242820564829323698146283499590919963491707945702476116978905991419815817549646053730291440531740249358145155706140424676700982559406885213923646070028862967605622193862508992312881555410954653080029652827391092313995190295759627072667896660652317029085068855823026904280688441496895356497944935959561212257111978536789815846429423072867087529316701035830590030984042677255070465323256498954631055900824340954862678191375833541599554007144018250336471214857739851450673517428362709290032570184877585915430448260129001232518888112255057461526193919460947277477991567399595075404795636525010938057392495505815090648485763902386279310895861822575378966136341139916097806859340395362820537074752262739460199964310998826225825363589599079469250791974429229635965642966426938818997393370272181932576432178281748274181506913441429364414677327629887490846016776390501984029187775214769801331472217869400408448702524699404341491498520618995335742343597476844764919243848275419555643677575798222238857042136305796456842896106017196460496302185302225173572743769042408201409189896800495347499872109189358697078899510683242864210051678047060040385160808383254523414250070162036928755182904743749197997105909459890186033472175278713128127427305489094191319524578127165014814472256615869855820053698504390147127403682610042762059925203918950072534873509512419684586830831930982093236698348749417629125924799565770514295766741231331040407924126451556949244131942665244831646541096225519727888989291880905516255837871377278065842862954790262881402)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [51628868204958794251931064033810576279671476491219294538191422,11463802731668764458848002012693751225159799412,93911471977830518446882830064675334587824028799606,769333741131947954020226407226374550691022875594609274,93911471977830518446932362178817379972095027729021,769322778442387607116864183548637757800751932422509182,769322778442387607116864143917629915754399051197731457,769322778442387607116864143918834560632219942456971906,769322778442387607117756688799355041182370191100662403,6302292201000039277508662794644364861334971175949015503493,6302292208307815089441107207339162712422139673003431318152,6302292201000039277504675110656961749747463384485760094857,51628917244817197149938562238589144005242153420885697542509194,11463802731668764458848001716735066168263398030,769324606746714632553674236012804868871075239088640752,6302292201000128496825005345010163893253582535673955767043,6302292201000039277505339724654854207683843223824792572810,28383000808003759968475073803388858059469497695734462051351001130654258076,6302292201000039277508663281541043637375555945615620068316,51628377710592321805968797541228564894637132508894025972208623,299836037099438003320280049,299846662568207819967615987,51628377776443931919214382419412317616061951023344859594642421,232513542915736088630448657799634487719197836227275186632895346464001560433663]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 68731328382665148136369199343847681556111163366605172789518891811688873186401367603911787019345301409433472285321646352022444667578932968884719725425641535565442383440385018118710232197426265081006834105997084656154954390507213288583115376996869097108895085793417051583722642648898437928045004061203824363786455752614825667650580191065653793885963568597374201154203453897013436740459870503593926785922306656264042460014171319550774705974348973717751424478084805447598424670320109781645807596245411566066044364963378635308395370971068567852253914276151430512020037365998801998931029643205648426648578464115698194017102707335462918290533103880158396687404161949833977541478008357030000869443448886343659984820734930096963433696367027813300001773867818028835385713685284815850782290940722090667497033789812240593626712761728715963167189578731831587587123690646748050876846329239893029102350505455802927594742367712724673240420202354157352456251352300327130430334775632995718322421002499375491568801466763104640832500183662222167191156345050192120067235051852020558755681133717100877640147640167556480552739267394364851408775510656050860647821204148947458187562287066540090764585446716557375724505287792493838791624193491569283780751114355605261338877175127714455032303286129998453440576077272073765432201038090790997800489353234547241375946731166499092609575486290958416108587418699494903249769589021289506473343572427226265489498565422448718307297500263804915087843414181255775729460483976407385654375892836137964867691178753773567630263391437589411003303283860611099034364090326834416939298439549544478054860686572260202887995807553296443486483452037126098986418896147295231643530453982633190145649346966601918848818631256383475698077981489231680446052826674492050503031938911919052776498581619844252223178056642420930771925152076754195828202456817079538603532539423505042782122999553152561431034825952100753763872278717993483583544124414325794847879332447183517177210625569520592212817369895210581943732062055230181641554905157289965002608692796818817777848923670788784699359673135571414945354781569742277153849159027444367290613334297259867379029751875937170011850841030274547557925259081040619374609614526143300845407557502299102708888049369552072522371604904881180160509617210833131303340003590569204391737776280661507478794635163945067650158598792104393854264911163060580367280964835003490688094075027686055208214009840017526997838232672485969229972566268599682873952094382512739840830525605087891961844628867108690269035657838596760638162856325124203116497154108282577105225657132652365341549306754392339746831224326471091752431169372163278519825955845293466423332627613584979535489971916424216873892337681898639706490349516455094591349693827175171083540852391305240161792712796163597945050925340834840072714072702125452197519032618312533619093026934429707643669212879469691154550448782672774342913557361516405013)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [51629064364377793369954364899764738916688341131620480038753326,51628377710592321805968797541228564895846057589786372715336811,769322778442387607117351040607282007773906642459186317,28383000808003759968442144708570869674176911263425487445363240303393264784,6302379022968001462767159586640573504575256135005182907548,769322778442387607116864143880141998392766693440246941,51628966284670485728879369721695278172576917414062669643928734,33797822252425529316511,516740059376569289558421614390947242597017152717362149148179911840,10142413177600141777082515439899811,34156845569443243731684073558135972,28383337859994450462853060160365678498605112443505117196385932575792977063,516740059376569289558421614390947242597009898129390775444836734123,93912497986338210646582767789372718445355559310508,769322778442414831701195805904685378012268224381736109,93912587189319004769075333932245809038801583232174,93912765595280593014060466217991990225693631075503,769322778442414831701195796001165063747240423698224304,3464721778320771480522722742745467489199000470370285258972229138666673,232513542888776141963273489092462206053145103209950860447209164500913494447284,51628377710592321761350965613726646847576398282543716166292740,232516193375105540228084362949068729223658024235408278915323789522348440573261,6302364048420798089974051509467164451404645739271753586166,1047147903898273548499646347136781787774233638127764215648755981049218721569527912102802380287]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 44822048772301235308149073647493977091349825652799167475728392961624171687632922896737773505873483847752520125781796599473181251054028134116232771934363036314243723153329970876260830704680645528462324535446320633165570927079720161308628026398339270131326129483979624393406209560003458812560294948483432227546421240959458934714542541558704035092083896231414860265684624528230138076937049193315432459748357959420689981154669644467620915928675149401437121218864388498665156010268514609938896311866650652474816903309283870999466564090966806953400221594397379464010576967054959295868183168129778680497690583284727180310476332655427013332653838016180170198369476614730719011526509285133461633312737835893023165953622125842979429163624661864283356625816015738695317116964561273800476369028207879100630810888262662400000731185217264042170647436127669078111908735909144494691718397462640806647806359116409445965805214815385955056391264715384726343372984298973565607074998039589816420848043960564885327676406830219574419506645945328934935809487213111382850970906403149972218631773247259494616360353547857897483242240581005242495324514257648470158957911226005625473962163844391423224846546988100469363725696167052667630769894749650856314134814613974359974582319825916811198501565544452427479580730899461387221615224121405330217502026548220121186753376394994691996414301940126852535209796734615626459315693043501210590911298270399059544350137669823998752131678701134380604532227327970616132077845453517957879032786479998720773588989047468357261271840939174789120428163486223331938286107589870012785093521347713711835594853803460356981162868239239594037498811259228322249719484589916241145773695663662927541278379567406270240571185469953174815786009938936067247974904313998569376161331867807188317866756115893901480656377249728184609968504065196861022983906936209769682842229050875592566139483667789409498075307354041935845544990231569948864965543020840657468226188169475797241512778133577405219972742923984914362209531319032910503199789348575516709878982825134610764958092205962133070496255725556909148032570066224901391562905861805716669507971702833516100985826668819251142167368804039864422289306650727483976569467298195593487687346799483487976494849539468331264274353216625342469580017285470002628938595645660155244071985473945675566422059307149173143260139986189672437782417050794757776646240100524033360748188344777389809798040495191032901535579904938132527289976957647292864157161387683097905494528942293199609088363846722985212264620185569848692057004208627155609654506620686282100851462102282960594027900869777618250176617360906014952224667205665068838667513198040685236264911151294772310469533387533477357405638851172760961930061045272509781717040355159529897513316904807781369940544424708132443306965255579214371647573710424839908266117743504930645212406137829182841399425969300)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [51628377710592321761356414784868962433622596833708471357822575,769322778442387607116864143880141703172788525544527609,769322778442387607116864143880140079643110860657252090,769322778442387607116864143880146720561049392938538748,93911471977830518446882830065708352253752740435709,76737593905567785696406191260357329014197818450172675779483391,516740059376569289558421614390947242597013526087603380630130906880,516740059376569289558421614390946187396727451899756488234816591618,63078620529366368354299513475457446881871086096390071188576003,5675491713105414849077275172246185400096683442175067825353813161367301,3464721778320771480522722742756356525265018755742877546829680179205894,628634369274411300424959518804847320473380156708504369258122467079,4071374886409951781294587774568513387168680050718986260634832011319049,2238262016751312675039024653281725819634133048700240711698925955866287986623371018,28383000808003759968442144708704695923439577833429076304887204967668012811,3464721782338263719726703407814630751954328974006789596526705613494028,769331548879491954342535584651747421693110066647160694,769322778442387607116864143880141998320702502332553164,28383337896201978623225185919853185605604847206784142174366085094468507647]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 78978408172826773842019192759579409891121247083006559234190596272823910187894107262581730511604824634254557445856020381772544445452910602832269418203925505860494936875794146773372027303728999765669764034700045645843779501631839297537914915903587859493944320434692331847834892031161212423700170442096027520426679098929551098918979164539352481815322064929131039449555812489756499418500281895512765420839799147526862897045955550677741530419203927547073902483013702995367152237847345531687491391524869569123958909057023710261539318428385537954959687388366070604783595913448714254025143129749800984454084010906005246545671960509619897414056010943647456877210907482322774281537836243996917949812707033703469267605835144227787083862462373681368074433574278925303516120866076338829637871087241057315714475952523161258840081799809783304171174865539627500645437222475494052140019647616491561229133696709317030950412891704655044319415479576646425099751794939154788235288912925282458172341932903073926146723530633683153073651914736322994124076334822341738966982275555601309135156144957048297110841911644122069496325282124408047318158335457229075527972887263359240811656368927426957553553908366520497009977133699914414361729230145217733713178636706516011570940817238124797235426079421955166983628956493829046248206911476406754776949951012559685236494465900860442860524879399455205214506562843264735658510476511386183745549651214595042806431658097997959909411364241619305036016756976757191976491620766575128852985162000855908356489543718550967929240050228921364822024057015254063479511058627552024081045722902327079616636429723055182945347698601079164300906063252474868656563661415256928409351403003765703660829945237943472643638314515633405324193441760497459977984702195895529761528784704761094844179538718310711125882318835560128482942734648420104560741399127997159711794270595460073040394358540299891838884574588088527553924068245014667417338445384577996223831273472620401897843745018224159935549840484768683116533443590572466683404452086300473141628746205557711056310427814381541627439655664981229054997016301659221337534206809060458649770439729790460643016937623948251412570524413066585051387596140028690898521252747197546985693171492327469018428067733416659873129942484339861749751486179171179326889973661151563662019476257687472057019946592777188503518375586467951500371367567522068067468998109194540635538025524441077842915593597680799086443330245849210415591659921973132199794615866018816775893191760321971924227863091630425074677478402194996766076660070327488705637554864571688891192001422428881795408513197492335381415304524704047157516214230963824218647455648099708319373624716246955196500770286831659540427097894437257571600463380287656516736919128186127737320129722265649425111018466246532674053302531510348622474293592641865898488754983695750044046869651142236510999804987885750696)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1399389981893159723980468959562386006890763]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 268 s36 22528 (Replay.Compact.unpack 268 22528 8297417168925553941042710019346291229429232343282190332555972337025037217128080790286829155775312623148965654148499022563581930033608409688576206431528965196299228460828233751942545466497656178501026442800658412512304517180937729127783458765150708879558898877066077368842224887032247473839098799360669737879435792079032152416547724345375817320509234555045972214108747426373996946711382708662099090345924102351855322146900313416960357518644086809817988058214765641232631774397421859109168352071329216984239214718721476133156966882175780679949714121085403054338020632029705046648424461508399759055614411335115457264688788304417213604036789295328108629817913411246258794310926568961030155931335544732616599580687024470830225820884284680773699735999841145000372680541180467736045509377302499996843566791667235670065435460647534617719482729056538087136975778506225892064266649503329501052319353120449339721768657726481029163539926230633343751355938007065568790851758189386732197893879136064157105412773476153577877977454853045472354275270987229941734336301481561806630252816048380795391209180639599526598634939994403553484737067728310780382668593203535701397718900585405954999665140111604782519977587766796041449637145847192028636339609270749442701499916316369170904905763193384715171855003879409448349289599864144615515154321669472428397280777903424655114194949381488909597964153643547733691542434614985167822370293811408984024084699541016639956190644607090348771325028151292994410869644800151363106284601624606776824958973687981384777662181016520)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520680051974843381573285852591439714668432719634681045188608 := by
  have h := step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))) 22795
  rw [show get s37 22795 = 231584178501592337520680051974843381573285852591439714668432719634681045188608 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have bit8 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520680051974843381573285852591439714668432719634681045188608 : Nat).testBit i → i=40 ∨ i=52 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520680051974843381573285852591439714668432719634681045188608 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520680051974843381573285852591439714668432719634681045188608 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520680051974843381573285852591439714668432719634681045188608 : Nat).testBit i.val → i.val=40 ∨ i.val=52 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
