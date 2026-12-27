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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 1138699))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 86321394720901) (leaf 112709673787525))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (.fork (leaf 112711552835717) (leaf 112711552966797)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582)) (.fork (leaf 44533509398543) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 79724190736521)) (.fork (leaf 114908697059469) (leaf 114909770817679))) (.fork (.fork (leaf 114909770817673) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844950634499))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 83417800140907063963435012) (leaf 86321931657363))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (leaf 47830836371475))))) (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171)))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 101715631349911)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101715094462601) (leaf 119309428007063)) (.fork (leaf 101715631349909) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 120407194837147)) (.fork (leaf 102814874558611) (leaf 120407060603027))))) (.fork (.fork (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 1286173) (leaf 51129237069845)) (.fork (leaf 88521223397517) (leaf 103914654638235)))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 88521223348365) (leaf 103914654638229))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 86440483642843358226989070)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 122608365609119))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (leaf 122608365592719))))) (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53328528793617)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 88521357598865)) (.fork (leaf 88521223381137) (.fork (leaf 8265006124671624741008) (leaf 91820295217283)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 95119098552483) (leaf 99517145063587)))) (.fork (.fork (.fork (leaf 125905424130211) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 96218610196643)))) (.fork (.fork (.fork (leaf 100616656707747) (leaf 127004935774371)) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 101716168335525)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 128104984289447))) (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 128105521160357)))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))))) (.fork (.fork (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (leaf 1417261))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318390292621) (leaf 130304007577771)) (.fork (leaf 103915460059301) (leaf 130303739125925))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 130304812884133) (leaf 6936768500368374268044)))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 61026184060943)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (.fork (leaf 97318524510375) (leaf 131403384971431)) (.fork (leaf 105015105904783) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622097)) (.fork (leaf 35737416605713) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 97318390276241))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 134702859460773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 66524816023577)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 1531963)))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 68723839311931)) (.fork (leaf 68723570860077) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 103916399665325) (leaf 103916399665309)))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 139100906021021) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971869) (leaf 139100905906333)) (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 35738356244511)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551)))) (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))) (.fork (.fork (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 57730333745223) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)))) (.fork (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (leaf 114912724082885))))) (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 101553901283135817486237712)) (.fork (leaf 132505178579145) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 51133264076869) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726248130400518164) (leaf 121510599237829))) (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187708924056) (leaf 1794139)))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 9224371956933029675162) (leaf 1810525)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 105180088500219139439820828)) (.fork (leaf 121510733455517) (leaf 139103053766813)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))))) (.fork (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (leaf 53332555800657))) (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 128108474425541)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 134705812644037) (leaf 134706081079493)) (.fork (leaf 134706081079461) (leaf 134705543946405))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 131407277777095)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (.fork (leaf 66527500738633) (leaf 108807456308923179341512744)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 67627280851019) (leaf 67627415068747))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821)))) (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 139104396091627))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 69826438324271))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (.fork (leaf 141303419347177) (leaf 141303419347121)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 141303419117745)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896979)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415269))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377431) (leaf 69826975260759))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956185305)) (.fork (leaf 9187586568371679461560) (.fork (leaf 2056315) (leaf 69827377979507)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 141304224719085) (leaf 141304224653533)))) (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 141304358887647)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304359002353) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 9482770506747171700960)) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))) (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3440913)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3178773) (leaf 3326231))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (.fork (leaf 3162395) (leaf 3277083)) (.fork (leaf 3359007) (leaf 3440927))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3391789) (leaf 3457325))))) (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3506479))) (.fork (.fork (leaf 3326269) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3178833) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3424599))) (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3318163) (leaf 3375457))))) (.fork (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3178857) (leaf 3309929)))) (.fork (.fork (.fork (leaf 3309933) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12080021511)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080701492) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 647175))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))))) (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283)))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664323600) (leaf 13892714512)))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 105563719991326) (leaf 10603847710))))) (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996)))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 105564659515436)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 105564793733166))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 105565196386356)) (.fork (leaf 12080242740) (leaf 13893009460))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12885549120)))) (.fork (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (leaf 125357211287616))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 14227767375)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [6, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [6, 15, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 5] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 57, 33] (by decide)),(m.upC 49 1 [53, 57, 33] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 60, 36] (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 53] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 7 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 12 0 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩⟩,⟨⟨(m.bitC 29 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 42 2 (by decide))⟩⟩,⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,327691245096973,362875617185806,433244361363471,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,433251877556245,59379802542104,332092513292313,393665164447771,464033908625436,340889143185437,464034445496350,393666775060511,464035519238176,367281180872737,376077273894946,376077810765859,499223113076772,499224186818597,19596021798,23354118183,27649085480,55572729898,57720213547,62015180844,53959954477,57720410158,62015377455,62015639600,57718050865,62013018162,230919187501108,178140479787061,230921334984758,459649822396471,477242008440888,512426380529721,442056560644154,512430675628091,477242006474812,512426378563645,398961164933269543421546559,55572860992,58794086465,63089053762,55033827395,63089119300,63089512517,63086891078,34536232497912903700552,178141555494985,239715280654410,178141553659979,204529834561612,239714206650445,239718501879886,204529832726607,239714204815440,459650896138321,486040249208914,459650894303315,486039175204948,521223547293781,450852653797462,486039173369943,521223545458776,21745864794,25503961180,29798928478,21206896736,56109797474,59867893860,64162861158,55570829416,32174977212080062009449,208931102888042,477245766996075,490440443531372,543217001664621,477245765029998,490439906529391,472846644777072,490439904563313,543216462696562,208932176760947,204533591281780,490441517404277,486042933760118,490440980271223,490440978436216,481642737930361,34536448719079703908474,244119770468475,525629111111804,512434432610429,525628574109822,543222907768959,525628572143744,244120844341377,270509123408002,270509660278915,521231599505540,525629647851653,525629646016646,516831405510791,552017925083272,31947657353,33021399178,31409672331,33021464716,31946543245,33020809358,33020285071,66311590032,67385331857,65774129298,65773605011,65772556436,67385397397,66310475926,66309427351,67384742040,67384217753,67383169178,60941766811,60940718236,56645750941,302267762492004626020765854,274910391472287,266113224183968,266113223659681,274909317206178,274909316681891,556419732115620,547622564827301,547622564303014,547622563254439,556418657849512,556418657325225,556418656276650,538822176313515,538822175264940,538817880297645,279308438048942,266113760596143,279307900129456,547623101239473,547623100190898,560817241297075,560817240772788,560817239724213,543220758712502,543216463745207,279309511921848,274910928015545,274910927491258,274910926442683,279308974526652,279308974002365,279308972953790,560818852565183,556420268658880,556420268134593,556420267086018,560818315169987,560818314645700,560818313597125,552017925607622,552013630640327,218839483159155665702949066,2317670402008590994683928187085,3723878398533908715133967536335,35421892403824187412690,295012731564574974149791956,2416686261896018120986900336853,2505885644570463920013420826838,2525699939344351588941450088670,305884946454854524398768352,2476109802223759511185823535331,295005647204103767823323366,25962752021863695240977312612389100,23909610725211147210991,2416152817,4026765555,6174249204,10469216501,36780085495,38390698233,40538181883,44833149181,3490025727,4026896641,7248122115,11543089413,37853958407,38390829321,41612054795,45907022093,402469848453390,411265941475599,398071264547088,398071264022801,411266478346514,402469311058195,402469310533908,411265404080405,411265403556118,31289353326164871090455,33650536567599693697304,33650680682787769553177,394124871286943072905269530,33945864629959086248219,472847183614236,481643276636445,468448598135070,481643813507359,472846644646176,481642737668385,516831944216867,503637265715492,516831405248805,25962752060549764190503219527389479,2525699939344351588937154597161,25962752060549764262585005237047595,26714110299565811962158,257527913381994995692802352,2079954478262363281442927644977,110876397875,114094936372,461828554846805744978694454,2476177510334555939557612818743,2297839181240535331792960917817,3723878398829110705291095970106,2139382855178826834701491671355,116243075388,2060145021258005580073207730493,291385511383846930658562367,278084965896596592349352257,19797493857452180284986300823703878,291386101679666085457367368,102823137610,102286266700,113023684941,297423793991242605182685519,308311653576219430940381521,28042366043830084112723,229723062631056051436032340,102284431703,3773395991840173693419877044568,696981374102783336584288512231770890441049,110337495386,478750269027835068952154459,102285480285,3819501137640591711,112486027616,305886569966464981196738915,295004909280271238586569061,301050571450086497807700326,232141652212086035491459431,308304126367774272855937384,2525627403204806843238224007529,162185370026511246986551563982979010922,27747218134252147839340,255110504842989654262878573,3783299521305122794240196153710,2466236504464184582819367489906,470287788290532664729211252,67797605706495997883648211980384342393,301055294375075096216506748,102283776381,27009186215327559356801,3723877189608053071708579172739,70456386216624327301416111297609929092,461828407236833154376339847,3763492480381354750471275680138,10304702164991478401066422056653197,111948763534,37192869928888724754832,301056475002715806500065683,10304702166201142054406405964435863,111950074264,37634727005355653271961,301050276302176920407773594,114095002011,284125610047548079492993437,295012731672674566863458718,3723878399419406515654096589215,3179184781543543384335481311650,2079960525695456527984223687075,302259054529800367040696742,297430878405763610013012391,2436495720376259463441191571880,2466273982050450724810612576681,36749283289814641971628,308303240906033336071000493,37634654943360616010159,295011697718145550341771696,696981374102783336584288512231770889916850,207959003208440487017451956,302266581756288516842918325,37193104116044647141818,3733781915305984538622387294651,691534197451538212190534726467527252087230,2060145021258005580073207796159,308312391481982579375968704,301058836456195225305223617,3773395991840173693417729036742,70456386216624323759461067773664432586,30551177281039104840140,115170382285,2436495720376259463445487063502,297423351269384840449135056,461828554846790351815905746,30992789678531565930422283925426643,3783298311641415349487571767764,301058541254246842370396631,297423793991242607867564505,101210690010,479958604479581744309408220,70457359891139638563532955323616924127,110873776608,115168023009,23204007592447390939370031166296546,2832560357779561272978568679909,23204007592447390939370032240038374,308312981777792938081489383,302259497341767518455140840,295005647204108173386584553,37635771961429442105836,696981374102783355927101626065835537732077,2436488466673677722497690833390,1257898213499594034883698889201,195868859424670205243167218,227305210955793596409876979,3723877189608053071699988222452,101209379317,276871759909884336914338295,3723878398533908688737902825977,3733780710070000138483015848442,3763492480676610742045980365307,2416716485631858351272060948989,2050247543801734959974629413375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 32182503542800152511208951614057336449449385645151192262895849148928695501463108316777540974907765371538895150432221036965453997032874567024825797063721316873611412715373286769404002833181200909807996220459104591695282560101498175693477560014770577553089178928822771027215352422428666847518664060107108726650827090486117228765850242505197025739721523484298862851826144277300776736360310960182946480216520027086570780170151727197976440354322294410352555326319507450540141614393983654354517124544644098407057844987125193452290668724411521505885283282140168645357233562572039150658340429923775178016098238102742062559429454376822178210653038818234895473434074742613965933783788407936333005304201925613724044819789058157888679609802896136138192548791520539170373631855154339312324237586158670178457242738073561375358365285765682245345324484471169515815463399387791547325590559487280487594766608924699551117578022461130034680598948092212620451126241954680976821517526408335882164783645209400927151795999425620372440402545753729287612548433779515689464131190147865873534526259177691824241442347442597201644806681347369642434085702934250532211072766840246116413737964587744927480255386736085589500967576044733551702987362605088934042709022391051042813290971811327016228030140188197376272244113770874479389007551964301245940513947034325518967901464557465767945016313480788401760877165084833314067106393356368384167202610291360724027589244727814458896795396511659567482840209215189346483509661708036152349919503779414534126406186965295362813885540404077527175211107786500826882052759270832727603056031436601335760478734309988273379361292521710918043136241484438104005855411307033205761040804699827758360688807530316369939335600678172691873058071100419484607173841614438421311605817412424205151500426904295419639127644903050021869337339867366111063438053574641095180943012289397883654683883007116705167984912563539615594814732734664366780522999656537756387257959960416868922941264777426749712752775674711231816540447271318203903952974624971399855100642544580609911655190163145301603223775838171380901639635767248927558067679385444913997602001773168678429114665368835396689128064205051324858260146469482913014316875246207591878982072223558236803907904503870618834401313642780454646485547037250467401198827862342465890435575675661221744552461983823841293017862735165641782448676258936917708823274605252464878943558052610836401127812382210832861871380732743441005842712628243505719942875678406924557715474541793313883088106477590957795272076979531575966977235264794196473205764327643490981641497534281309903314751443760892019247710644343057851381022251101332619532341220987529307147004501556426038172839459679539822239043342107594914852288709973350764718657355784569636165344333875675706640878533290293889473126395340722839685297780410231511983038033503972108119656048905071934849864321012541603514917992779439041315117552863549708345889917344569060886759709999522447367085561597952236281312215178230982532092399685639702676114626730726800866439920945961598236417116716875912200647573385338211104001553654622705623311544074002056534982555392499715025525958091387148853937155387055772421463216245048307858406789309535484726126931387688395085366897378166132703347202994746425563344262079027113621992839557945917263462127009799118660186077324877016026065111849398824391340164251888608050371863404964855018747016482409731988216208706012193704235651093978201200477878618340287100612901735784975943814830399533888588308238847667017724730511206036501298556681019869785016414307858520012065389996621560116058617940071528507312673499551696536842045103023666985534944067841022270623233182637220300734367774739264270833625910648349645470467878855100750598951226745770326019258582779838344246556813961069298491739995800150972050398563515214867325461072089037633488042936038411131412174791801304286961141653671410934247147383629308110087933219130376524075931310734834560688655952457383203301254394662107347541174277885038211401541793459999324568470687478946069431873020989686410594877276222559860424417179279937146451967243915623412117610901184001185154497001947470403948058660019206258530240074503262003903469827133799154297484566316740715739068994303424461908142004002226482629089477190561811929138660158261650220692537346)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30506011840789780536692826153062912,3367345621852282965716307153409,25962752021863695313052498836361730,2436488466673677724694029636100,102821302789,696982703330828645146361929322973008728585,36749283285420354081294,31289353326164871647773,25962752096817538850997489246409429,111947453176,257527913670278155382723362,257527470516024240295744292,2079965361398698948907810525989,35130401201400319222127377108669222,2476177510334501825987165655847,305885979580639835958940456,114094019369,86176994091,110873252652,86177190701,302259497341767517918794542,305885979634683029876970289,302259202175810550217937715,28558900526089675536221329599468340,305892030166741407243735862,1822468994867658184605565195063,37339633152170875228985,3733781910583041515824864039738,2416686261748444168401519416124,116241765181,295005647150034184015811405,36749283289818937463632,305895129976429694563029843,1399389983110163726159224413318942677406548,422944090486426177749676327980183790694901449869630082732839801687,305893801864919384413311833,34831632655246777520987,3773395996563080669823899800412,111949288285,2466271563903663596975080739678,285340734711801393967174500,696981374102783355927101626065837685216102,83086648750900355681845256572353123176,287123632921345234632269049637967237995,691534197289090753966468613826046449030000,2436545287220325404174139560817,23204334447303388507430738125689714,489630011036498777707058037,3723878399124258614864468775800,32470161148251430589306,454574999821002989960434557,3783299521304906568672933286784,85080896283817780883480220993607144321,30992789678531565930450872033055618,116241961859,101209576324,3763492480381354750475570647941,2436495720376259463439580763016,23909826915584906826634,297423793991242611088888715,28337117550869238256525,33649779844097590301585,35420667275173707649939,36601258895891119215509,20284846164662158320711406885868440,23909718829193849738141,2476109802223759500190170059678,2505820363166608626787749041055,166172485690399667443894345174160053154,696982703574168056086794574960264980992931,34684040540910610682789,33059484033738884518823,288967363785980987213878185,1361288325845743537990507529104133618471855,4540129834176254897,23909772878986988360626,32321614270791040504756,295010370092931624862913461,85080896432399606458278514808098427831,256314707179050564649096120,83086648750900355681845256565642007482,696970071039894946381681397786508253991867,15416493386690639906371913330037695,156867403239209395441178988403123950528,2436488466673677744489534002113,37191554706249824998339,34240472037204135482309,102822351815,3793203037191682791817545257928,3773395996563116707419159270345,3763492480676610709047746139082,32026394321216353145804,165508845783011474051887919428822176717,37486702611429177889743,470287197922664710911759313,459410703171527897864082387,33060384698677232178133,6302367043769831216138325307157799729205173191165206991830,769326433623902865610743289260414136586294487416443863,769333741132116749360827961686234152507078789889135576,6302382013201020671067421300269527033391621454200160523225,6302382012835422254282710264487190468029824215671117583322,6302340108660476702634239528435666826763084640773245375451,769324972122243753977886153944088018520776281664656348,769328625876309861304933066278680679466140440423175133,769322779825208054602526512689840273870540105926185950,6302343099623354460201322961656244550866990547964954022879,769322779200710956488882804016613255979628859905151968,6302310171625554707836766876404018662414095857339946636257,6302379018948872101668629209335413213663141153077644235750,769328991653214282017765751273586167470589347463042025,6302367043769831216152282606801364426893637906518549074923,3763492480381408751883483223021,34535439789602838221806,31583672463447323907055,29517529023204852634608,30108185121534821667825,232141651671581512439567346,36750039967126250623987,31436639013189729227764,308303831273912288226481143,302259202175839138057458680,406215605132538870822867961,340930363831955191593767930,442483380261475680100226043,336094070185619924984599548,423138205676134613663028221,308303831273901288814711806,305885389230775280165753855]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 525722168786678865440939549709853239670960585243736165246620912604978426697762352935809455808109694923013592932197315280436482678908632401344327293917554715801287155006316885501856025798170907872477897599093197089302238080463522349492257345125273740511571889520966883166810503722999601079292567957843296595831660618769961313998060062900818150843714654944861849514557713909894119654620275219232840246763436869153483379006554166525009646152181275838095960622590746459564168510149611191215430891686468419934738809520616869636377609062872315173361571196720340221402649174712876572705465772794804057531977906297166437064756175059306965451645407960825980136362225862813041106481539706252320921310962848949900883291328881367999017456462128598140992544540204098673188960454288453850546926464186018935977796130586791029806437618731138326504416518900354185951450957616135631180873849828511163069298417484647314479944641209545391807996479849572133270836177863041793010183767737272284579912606653808797012297859380039358059782014087654111179386967756620226908336423568784681253711582178708204118027101883696950095095152232433194902403016497246027564618178664399058139063916141093934605264002219031692644951610954386779177009154567295233558712792337480173534170789315053204032070643563052703277708864055776257393395596158993824004165489118538121596486489363704312451932621306357517374983560017748411279445302607758303613536815406717885947625735853386267085200703721912272610131681838763359914753438012493527174100229224180105964044993710397725465507959028294666055318743119549216259436218339875536245096718311355168464232054154968730957150760784045785365254327799876660225339881618427491528126032597186016469167662124168700369937040616640855407934953331709986897114102981182439489719049429087329811461460858780094761039397882124050492768112837317610658026502166207804461245552509763107688781751056441631300447993412359059150132043078208674002316849045216959250793308879417308698732525455753698364829246086467355784387126627915304070258065870722463526278102188723581864492583468792080102665580955789688092192393929242645621005505075085474559720007833595338899853482802972550020668470919080613258439380308053232144233895906542208138874419262124628705849820595935124819153497296928869018025330090050086669180127498048091292914513361625963020113073399150283568226764830533104339664668699539038431573108511479029187763945494283139398991519784355841480822335024843922993627838874233587254977699145302046708263205795693905916951403979295529019290269384052536265299006089044351562898806826960996704605927344533967850150117704550271622182193197979364685101275325453870669212819010403810870357390036364497622466023012855747644803543347235730999655156646827825977798511365717064551727328594769248834754776810731729811233379298429458660620009289315511047757242646972697286649715859989284271531390009184789668374804379691148201097558709883349646497637599186637368762815144881007411132019390794511945156171794190973196211180118587656109351412594692918005229673469003361073362560630219107249451582394374700189814455134196513498423491019291332246250595668865699884867051419544463486741844067652878265405570194787921996483648918123789495107288893242522542712367518889966843376067892185276370140771898814448768695106674631508146254446904382055657537831977952739798)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [282918750245189330402219008,257528946796054668970464257,295005647186089374683272194,253902021276796855387788291,279289906697023172663088133,51628794669121364384721005671349191618496668967774088219726865,1257898213499540007081870234642,1257898213499503969488221246483,3783298311641415378067088446484,8600633083084024328786146398639126,35049271596843900279592537636475927,84415795567524424396280674722102875160,454574852247050402700891162,493256788495342665231176731,493257378863210619048629276,115167761437,115168220190,4169524719433412293938318611488,104430670881,475123491568991181428036643,484794898125908214825686053,489630601404366731524510759,109799248936,109800494121,769326433623902865610743289260414136586331870811788330,769326433623902865610743289260414136586314278625743915,769326433623902865610743289260414136586283492300166188,769326433623902865610743289260414136694422659915191341,769326433623902865610743289260414136586237296704328750,769326433623902865610743289260414136586301084486210607,769326433623902865610743289260414136586305482532721712,769326433623902865610743289260414431950414230324909105,769326433623902865610743289260414136586237296704197682,769326433623902865610743289260414136586287890346677299,769326433623902865610743289260414136586237303953429556,769326433623902865610743289260415760115987537412625464,30255578934535570723899,34682797512225863111740,93911471977831183060930254636901658097979804488767,93911471977831183060880723736998418986292618073154,37339633152164432024644,51629015375420936121376432651063350322074169770399200395793480,2416677798529620899475105158219,6302310171624796368161818155135205402531776649290434876492,6302292201000083878995072171952816836372039820326775231569,305893801810869576514278483,291385954105665107338073172,769324972122243753977886153944088018700970844294354008,6302292208307815094885625078123750140220223409634514965594,302264220284781501363098715,30506962616218127946426125511300190,3819512132756706400,3733781919733761615448401384545,769326433623826634384779336512022375496646346042643556,308312981777792936201655397,3464738239794538255279850867125876650204613250209254898987106560382054,249913038346299138246847887147439756393,302267467019816075650634861,27156778182317086839926,422942081642189444508911263915749512676722091897975946022747772024,2179039251643550627919248626810,6302292201000083878993742943957031920499136013266494821502,2476109802223759500195002422399,308312391481982578569745536,6302292201000083878999725281333497899869999378956274766978,2436525944407211570107343934598,291386249379750242970801287,264782796933714012697236617,166172485977601756558102564550025909388,34978161647371867460749,2436488466673677744489534297230,2179001772729533281170834887823,411048357058066173695497362,166173297343346817027320409715485774995,160190797717480926928280161294508758167,696981374102783355927101626065837685740696,2337483489923144791385045079199,10304702164988674459872449950356640,2436545287220307378776486646945,769322779825224388156138717736086515851696830800336034,17769470778161000238398614088029357,3921925832277013384419533460655,2079965362136568718453262357680,34535493832798366831793,36306615475246240863411,10304672454428764718536550725424308,307100218566825491315856567,6302322144247101412726465304686642614011337895184996897976,2436553755900015493231129433275,2297837972314715717163786212540,769322779825208039980612871232684796581903813509256381,166172485690398457189837095243128575167,2238416850724183394544560215232,696982703249649489134464017534816590238913,696982703249649489134168797521465664574659,37045314008291889779909,5397357526731373475494443725714463767805498566,295012731672674566862410951,19554580314809042693171859540841677,295010370201160965587342543,307094757591989314265683153,259945322155253498645157074,302259054529806964110562515,6302292201000083878991748534026175084828360951656137495767,93912497986343528045383368948494476547760458437849,2436495720228595419067758449882,2179001774795568621825156584667,302259054529800367040795872,286547741313379242513241314,2476109802076023400422259463395,308303683537808117436683492,28042438110221288936678,27156489905753658496233,1361287663909043520254777381361671472125163,227305653569578170133058796,290167877673984457310770416,422944893955445311531342189308082694406378582916075613306270389492,168822178809387606603971444087015478518,31879811277092125316344,2337478651710892959462247535865,769322779825186261909129931171023140607036976436745466,37192905966481298560252,209169109619915558012523773,769322779200689176423557870277577790649042636319102206,2357323175976059072650696004866,264782796933714014039348484,259947093583189105867265286,2297859734160186512993977931015,3464754696045805482925443064020277523594750831491072753983407726925064,461828554846816746537981194,290175846667452899757823244,422941277927938087421179827158517068340965364692995884439089845519,301058541308287839143499025,307098446706524521676903700,307090477604956506113709334,229723062631075845329589527,36602375944750834128153,305895130084535885419648284,769322778442393051635627423820821726561371001160602909,20852842772501821809555395412170014,2436487257009826217531498337568,167500902667128020416826783050263827747,4143813095423579428,769322779825208052608684519012466464514829515505669413,232516966667292005656519112615205648543989716448795443303103854269931821077799,168167626213903181131345639724951934250,3423140386208716076,304685908990807507532911917,3763488853161210035830299432239,6302367047789362170338128892221045725626731816967651071281,94767125810,23204334450932379557535878146889012,27599482034482358162741,2416716488878863553430177355063,33060024492055870608700,162184639830034395465161396604795721023,696982703330798934589699265315005591983424,257528946742000473762338115,3763492480676610709049088316740,51628377746512378475896805002578948676811468567867450262689095,3723877189608053051911195858250,93912676392299798972697543327200305727771002934603,34535439789602838320460,2386991415807583766335438624083,422944291353639791697000774702675410871105639095643935978349532502,3464754698255639559868549627696459160277487456447410654933179849905495,19797493857452180447155474391045467,2387036148129485328603557598556,93911471977831183060900544075811198972403344086370,36749337333015270102371,28558900518836120726619945607927140,305895129976429699126924645,6302292201000083878991748534006365625019990064692314379623,305885979526585640750290280,297423351251352848142472554,422944693210810377437840297828195944837873672061534665743321929068,11151712112846314364934975364545932863846323567,36306507388855183971701,2476167837747515523384649160054,19554233678300153756698561294374263,297423794045288006176937336,302264220284781517201020281,166173459780896683008791194393155671418,25680714304861597832572,769331914656488943823602158643251600036628659328128382,2436525943521749829172438275455,302267762492004611255801216,35049241881443712377145271124759937,285334093019179959473771906,305893063778893483495560580,2377054044537694143155753457029,769322779825066481851359762945472348704842707921147270,295005647204103770776638855,51628377788416553376825175698876640373103084479253689163978121,74445774203715786664649797383481398667,284125314881608709078586764,422939670842744324954291035726209436856785404164498722372502295949,2337449635720280714297320445326,227304768017763046341252496,3723878398533872664338930374034,6302292201000083878997730952542182998382733643342660900244,264782501767774641478079894,6302379020410953591059081517783897454909217667966953985432,17931749874120247487606912100472220,2436545286334863663240038782365,168829075670569355007366248035295827363,24501794604991983818438259325310373,2069166696128345225447508863867476994954662,2525695103493445145635467236775,228514579479236175826654632,226094366260204621716723114,223678285904993688700589483,27894846077250054002093,243021246520722781740602799,1822468997524277513190264509873,276871759855834540557342130,6302292201000083878999724713396309974199947324206098027956,295005647150023189973276094,37634727000954654070211,20284826335851861729320266833139140,297423351251366043893142984,37634654943364911502793,299849023337181873363260874,213351479155282402505389974711704524239,769334107221155358335494546709353986156520123498370513,362693684952237913229596115,304676020346983128644851157,307093871986212386994329047,227305210955804592599897561,247857539806734889492551131,227305210955813388692919773,5709682301696517132684382637595283649372755427,308303831273912289031689702,2525680596383591735890014737902,2436495720228595432264582239727,304682366351142062699189745,34535439789602838386162,6302292212328104383303897191955171523399854652138593064435,11463802731668845588498507353311163199247750645,11463802731668845588498507353311163199247750646,4594082886394811895,3927605124642084344,769326068516135151014587598732080234624407840377935354,37635645810052944598523,6302343101084633057398511435576969215765906076869217359356,6302292201000083878999724469938064042960527057948742653439]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 33750558873219153548260096962801909785281276885772652459835859332139210078640173214236305812400765397786570456171221666725807799551822316505365242298865681268040275729253942804514874305581223642986311527675997277663933708584501361046285932063288475283332513887819518697168690295509248450487075222701350039588340565034670194771190451387070297881912815828656457791848154723065639504672232867916296869916882242290555453431112514793693489927568807751273822621407034747410822134043849680413352596387455271115721492608020223313098331221817385465589240823796512530065903827402275937160004327115920871146608907348712788534402528988858192284148088401644552926282431150152524322665553585233229319411350427301435689944249907456704548753323070321419917329120381192283499393294370023385549452532136793278990936249868127165421269620437016340989583026624881615438727833452527458802722922280759192938752860122238020975631498213616221958219315206204787096081820972895119302022331635832582239321978952164660516733306751114497570644474470602232175523000374381329224367957453647432186725586988962343605426395954848982044485758535481669658665151196878404131097328777202389737046095441528499930550026001547815600560173101050509634008146915982613157103791702964066286923949614540685744242998774004076684450628051249072912743275213756455429382254509555686879469940272524275789321822117461590348598134899605640069718212243219168129096180768592266000323685295884088840824458784228734784934927279690493613667897187098178455777638650442239429240687562653249682879980663808963140896929362480495744121438874512429358898579603139193939679152673265767324633854642086378747005514014391969504415585982391376243513286768564484934268311411821193615965895371656851741258279220994827201467938048962233096831800293808750022099384702560490398990863863323904672216597741464591994750350757054077710491242233242001716242821644017184854174138973916713543166024311593205583842164258501662684425763142555958571987550929154527025740607943376627973571396069952048375787173599658713319045946604328987211365146276393271146093094531548771826504141372353886718594142816945148320189834719025890328588833127945763611987970526996396204832671579461832181141673765202703643761142932344631131200465623048831451664718665358127432655634806233910778140104374325304363160441877094829962310501211245124517194182619603342988114049592932416929069062079826530349188871086657966046731606498675991932952390081189491417671277452836463207500643674284841350730796350844442247435865956402112865582461732269606762048998646533098824646647348775436611342358057371737741759211951966922714576171670859897927549869077736483982099410006113185225763100181330440087653098084025556255253704987440215076410008378262384740345149144396982555039225372076931987812128888278512772888732922322969451523628305776064817310147086890662123996691445348469289324005080596778597184501222121026286331369715663934929440213513175792429961540506049830340601093026540620213120231018046062031581791516281536982179345408434925999170464358492703705056972135593375402229533535362497707339646625964596286796216212056746165457859057664727312026849985053709032667226353489168528801816345815455643534861690522770075024043463902906470490132565057284714928668653336547817062204835306540186115782414050976855522478387864931754204408748471758746437615470357664389144900300670299541464009328935203323900984436009559221410668039637729076096176681874217980374271431610033256476956276118917150199313167310995459784400387836001567346896249662480283126675360664936737747402001141934812854244240918356670330624067576205768061954240453883620696097402489077904407844657116357656161514595121458262694152288310209314177163150403022475591477992975110586367806450578738309248124538807196945727946314874453427279334936350336997751713724516085026936820757350063720435389099106855348948702269054568473813370386742047710844254841182983445431094)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [6302385006721570922683217395246837942767845748304946796033,37340443892473248224770,37340461887071689807363,769328991742444492047381897841386360708751534052742662,27894846077230726387207,6302292201000083878991748534006354743949743770081359959560,27156868263103848158729,37634745028553745962506,51628917295706320526083536128608627570000524361912703392552459,295004614078322860752016908,297430878387744801109087757,459410555597559907776632334,259946208121428378947196434,279289021235282238562309651,1881896165367509754192568358420,2387033729835088219379450680853,2169124850849731419436969727510,2990941722028486155076035450392,10304553583165017636569135665092121,10304702164990592434862950156375578,20284578701906152033814639065142811,6302385011106075807432068742562448137590313311793374172708,20608176124192823071773857920718373,51628573965812754812155740619936165568965498619750468267152934,19797929666752245540180834546456103,6302343096333325319594999762167531023727743092318638052906,84415876746671973370733302711711667755,166172891338591740477356867314714220077,166172810535768285987940306368754325038,3179183572322485750752964515375,37339633152170874705458,19797493857452180447151076344534586,2268132247813176961412035647035,769333375756538620629963997965525459613336912625538620,461847149182795861154797118,265991427046897935565854272,1350389322679107626046644106750268573062730,137752239000742619627779823237392694635347325785692,2505892903733876423708277282397,1822460533715320677875035838046,422942081642189444508911263915749512676725719265820672261524952678,296213834703536110908839528,51628623005671524022241985501671897420957748622302157483939434,28383270488110199274437170777970544271994083413678667153789571168988698221,31288920899224704030319,51628377785423398023576940345998133147337952358172436679235186,253901135869125508853241461,2525695110135119790055116445302,308311653576219420471170680,1399410589795486789484453142734697555498619,299840169314225702336861822,51628770125238331891836282565878156895946913858980409381623426,2505855422014873001692840203907,769333376202727769775879593858361603392398288255325829,1743219071688496655301708256902,232140323776226381212030600,227304768017760847317997193,10304702164988674333771660383983242,2337458098201018027696659273356,295005647258153567937762957,51628377776446855190130656373945641450169275482093981674378896,37634727007558166058641,25962752096817538851017276697384594,2387033728949644492846276318867,1197934844983480790348695737090046016689815,6302379018948872101668629209335418051137397209237114459801,33650104048291151484570,6302322144246387788880777263361596000786715550413424826012,6302292201000083878993078329959139463891155971814675060381,6302292201000083878993078329959139463891101928619146614430,299841940706251251742545606,769333376514938183281096691140337658075458574300616508,31288920806856328877890,769333376514938183281096691140337805793526352052885334,28558900518836120726630953609336664,3464749760737582263763276086018019323769560954355437446269473742526440,422945496557172985939752048998195096825282272012431618227008313343]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 89265430440896578653012233985478461864205872428103816662446796320259785503923455051234565943003499356154202960811134530447074896950652260199888077305332149333812557302854707694735278088930034111913640389503034804894026512401480165230520561433683312232053777554582960992836531876895282733538230079824855178310560047155365691136669289727739285834719524103163007646915099580374867015157342488096167987582814176492088720353079690109675797130806074557447368752531562709643486197331030847883740852885574104068453849116010715852534272507837277826356398173435780491845023990263483431909947050588505701105293966400149191936030528676858913139782143560830479149529392297357826679608278772876568380928485736446435838168851614802267619083609949710163544405930290065932316954943698624277356716342529229143654534405296792206013083958905046422280075759788653054853682981784831369770121464166556009844535197499014475288296051366176026311223024750945614595780377633064572123571560963691515941719051459434021980066426705734891904540650712232283099232223944166361418716452245542721198293386745927304540646666883887992562954699017463386999427716984617120942000144630318180398837676244519595548755153625960151513601740960652802588841579384950843644327563715167714298027536712552224707410118933448276935272007163551353031102180601079009434196303946438802988608663808574781008099686437103646657789189151042985097633165000767685719377244346894569449247484683373915473047512354538259481946682172701190157592781358537434544895740303146431901782575129757738937020591294661997200139942291045760263498633163670293177026670762576394654526114939556389780211451211948191776971872800487561731911906035705386925853362283410390150240425621518640846056361043960444504354234203131141909829420125187076599049487508639629439403038817538790015119002851514833870034812510098967879519995736789210849388128617524178230968458086459470105257447945102654466468449767457738732133689269546099766502811950921145530142057312934372040887595092004590225352860857955064799834929593176170527819718807752568176492284514523198341962224847556932866196297127323213603054358467152042230267572789660496233244436990945929001824848613946959669604672086622983155551671144920031030066489572244050976027574936933377568319928209291009428191048836714438898919312949186411712331716958666437175292459317431525874948722925900524689267970869126899826050253616982505318074426462431617159953182188689460691137042898886233934828035192387957049035079187936616884361937690856665482875169805693566849983569290513146471198863705453923535682597146679633864319334111642795808900236299033396976467469830316567566103248676864295163841494991040341349684364051421629702925787429481176009380523420898948055979921038211707329091249272940711549570437041684466464167808391989464556000146878510782956410874179700034351634500209513655750031507383338865478006674598165598118373940178049615023143326430195485966937291827811683005180849880030505593180333717912742822093194028770839827107338434858464750039629287778394956972008149763772816540409436184568896026097075693115419481412157713404496963850530)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20528135976995314944658188500899866,51628377710592687136727631232637485440380314902676234389035136,769322778442393051634897257075090266588238486699645057,5709682301696517132684382194459028742048716964,37487243104964090763441,270825949751560991858006200,23319422911065019685050,163512407106055497606972960848680130747,11463960643955150524315198909921068879080724679,308312981777786339131889864,2832519253416520878227651762378,295004909280280036022065355,6302367044865957308020232332788500646625361416515682441420,297422760703314519340652750,227305653569578170133158095,1822452069906255648387078723793,422944693210774458842582766060547766424634869205416539065696262355,2297839181240535336186712070356,3793203037191682791815397775573,280497946928776278099269846,305885241656822690489342167,769334106507357284752195094107414601268192355559282912,301050276284162521898817773,301050276356224514788038930,2030448969196167534465169660182,2030447760270347919835995937050,769322779825208039980612871232684648971922426813880604,1388518230497150359338124037827282993125662,2525699947904559663630645041439,227305210955813391914637600,227304768089831635495459105,3763492480380958365525756188962,305895130102515090966092068,4278471909355921905637561997607,302264220266753909519620394,2386991415807799945715159046443,6302343096333325319594334985910361736577927797210487593272,305885831952626452662229323,257528946850100063522167226,295005499630151179220687294,1399389981893169627500783242604585198918140,6302385006721570922683217395246837943210567606073976035837,494463352555136346871110142,28558900489821458081802910115568127]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1728709326352121966886297866005320394327270722180271806302441337119121896729961661662560885013913952733068041305889807625980854306919293520156386261585980487977986335973500474397150750880430340836912522028487552334188273940327666106039876459469632500815687196320387667644989192524187745560187354450203616865048001483188907702418195826115177865983589148150895104613813444236950466291800058070650044135374757875018648491600038734419731716041587706114325138957994167688590059120970883857490418737893605525679815767362059914393535936347668779193754633475471934466164772134948738388486781533640531691217482272142110757521248008175221541524146110309115933066879347462757968116150533513136130571029974283488059397054039001895677796568508217425212207196180387861119842537911811927032517234024500392991585980847206668742630565671237777315986083171635177816860737753499287034430636254449914851965445860521431168809402731873055102394861449049823254775451324561389305485636170115686539855150885467802165251271811412381256364987899159558415811911943724089141316037116055771758445635291465365215233744085337297466704079378715252555592084384927896490410039272779531253384295740236411114866973120948001860967451947642537312447876696596460257353954412612989567178027473061369802905893747748086935941630659180484304727405523116647292501850437589080389006810232608784170094937249518293959759568297543536005496030386308555480152664048383509181187613870510509896603171276991552786637227136116135123754127669339887483615757722274449282716529945997797551555784932955218285593489314358210077543599827635482995136067741104722469590545753676259520882600613610091239706226617345005928992401288946178797123222283821937690234365754694740929640605315150650800374246109961474147381798101174178907890073510341873518463856021198030919399752530184229240882592105471564485227431891070612681116555856635590046471462264423205556467474793514271044916775654322690065172683671963500504449908136926741883039443905821061188086769413124408499239816261389557067376365629023559851206028301671346256830850028849990611224404361144202280285473674448664320684827471191618483663674896886967372083390143354141943435900116652718501409542199588123392858403773803676421992225303656594459240217797842799374790599064559429003865757269233969301457983454499535717962053785819467772160273108697397892069963744014341072481814740174980935491763426150133155892846572442049819269517562769712165114042293454258367604619392357088179800674356813824649030566841219335962947468537183867042954346897811485194537638616981952027529508450902376023940105020401170581258716867346998753320182208538620109869464807897329479246992075667632447643818244467661714979246529235752118312371155699932900504854002542033960636195326205682194255515480839390658806093002073478240568545630054529371832509381372574843151965252730725784832595727794436301522090603897341431743146527919664732130653275803976540603874973153602911172893149073296242828348084395086272007763088523615421466658595109809787352701362244246408902173002871673860524968)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3486193907448908450652113345024,222465965398034580274715139,3723878398533872686337485445637,295010370147117773816502791,3464721782338263722719858761068293341765783120407758037286819742226954,10004900213550964860414924128116113914126533961940660263435,9931340427589402195213723470812899073312834484075847358989,9539021569127734647473986631862419922306437268796845201934,79549735483021018723206115319015461284369662714043253696928272,3464721778320796000451376596896412519436752198730623788826888417450513,3464721778320796000451376596896412520410426714042771241319867131042322,187009140609789565429537681956313430699515071721820640671711324556231366685226233535601174,37340209683285479627289,28558900526089675608294316799990299,28383000808003960835697677082444466396246884726809067469101247614639348253,56377825827973983312414,3723877189607782855722345994783,422941679662383300923921597180214178996146929212646249739458189856,308303093241988962637879843,2297829509096108651813865265704,308312980876996044913449513,28558900526089675608296524681812523,84415795567515961177601501204367514159,3179183572322215534766731336247,85080896283817785163665322033730820664,1822460534305670535827316447801,2466271563903627561578576091706,2386991416988733892787251747389,411052931922660649335396926,4040782583748739252703300098626,162184315222353895374032518914072779335,51628794645170639500151343556726100521439894325273966090525258,27156904261108635736654,51629137975064570277196355958084389504009403800375638875576911,4248764971648702724182182468176,3464721778320796000451376596896412519923678598952662758483378549168722,2179031998088632935745348803155,422939670205175293389849615920343441432973854110478240131919256149,26714002281350650698328,696981374102545643634264981916586035649113,37635645818847963880033,422939670720108762359234622184728638290934101842881726265396173410,3464721778320869572215075363797175139258674338641315410251400835897983,304685907621590061551491718,36749301304219057396365,307092691520710045159004814,307103759260823717947415185,301050276284162521898293906,297422908529473087269968535,299844891680750355571579547,2456268906358843221427883907741,30992789678531565876379096182627023,28383337873166120808917172524015736958032272405843338609322381781375785686,270825949499359412725258972,252571494337902819915676777259990653662,6302292201000083878991748777444800888263215697501257079521,33650104057087244507874,93912453384847813666476043579590058419452743654133,31436548886215157979900,1862084288445315304944275397394,257528799204083280590969641,696982703574217560394166525173456816282424,1904750941136227919184161756435696172142673616810880723323784773352074459048254296,1904750941136227919184161756435699460655183862599847819849221792363047360135371610,20122368936631224314107737525558107,257528356446190115055901534,297422760919513692418055019,2436495720818981314615835302764,1904750941136227919184161756444681119547291091012500466553871689958415595291483000,2436554964677522463775326411677,2387036154918914045417848609694,93912007369943843054003297255652162340907214576564,31436512846421143690165,35126762546024131369910,93911472124836488965372823321343650185689614130103,31731696813386354170808,37339507038180726315961,31436620998791220075450,27747164064665387047867,264782354121709476276444092,308310325320560923475385277,305890997725591199973972926,247857392611126455057882047,93912854798261387217682675612946486894871841479616,6302292209038922752701496139397661309835116635991892958145,259946060457416992473521090,425564321925098646422985667,1257880076069948437562737531844,2169098254481609867387779128261,6302316157936127296405729974945579941029962552098630015942,2505875973606628843156866243527,10304672454427731124352693495110600,84415795567515961472821514555293178825,680645826567266807663659115866879775742922,33797804233626825137100,6302292201000083878999725037914861214775106981893401877454,422945295861604856320790722024703629030541010953761518080085498849,51628794660140071091090458313342569750096991553849320139267043,6302367041577088007633327259771999275209375717667892763621,81853548186593037870064481060550849173017295068134,295005499630151183516179431,1372184677047283867656652486919145144261608,2545513032424336043826134096873,307095495623888467509517291,301058835699517911549025260,2476177510334555939558418127853,6302385009644083379478902973750764183736335493459806395375,33060024428309432409073,51628623005671524557481650332137613040096207792311524516305907,769326433623826634384779336516859554622721548609002484,6302370039482812199040311732178349053985296757698915343352,93911471977831183060989680596113984347761446362109,3367348040737029935094938868734,3179097725453571856390997416959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2026927870746939017743786793283010522416778232347750177813536017889807302176158958603577965860904538112997073486834642831226762553180069194315325100089400134016039588740922552935184572262742585694629432154228914338756279630295862541473599957194203712673703646904654300010314566047202605464418235675124826496721768121953728063821900177145933698303758370362520276107447867105435240806080511167851149944579820028914573904883277022444969489426492389581950812391382765634638728920952178161670159022235251907714556191611148879456838646692784282328737775512631667208103615507023488261891819144321348164427393526207901579295041276182983488051120441230782250806693229676268117702418859922943183062381287898117218342273715086869010541971803735651768630355619411208890568067589474710742060495041015624954549120811466475970191205476613290707435820136927639655140556765893044822202971075692239032925109858989900750654762707578316611316445166809489612964549731970444107707506225676709711492258836900451707810861540608963889096740959847033932141424216552327519797613321859526826587963243195319410990025236943332688858990276580889725863892676361242996382549610884966287677772953710891618329388302329447310285440251578120667243355965224851047819200333183322581580349507047389372610037350936713730382021694089937599919509841183885356933733505932810211274045223350352333969711694326786069842469110296421527931058803951236934210555823580640461120722101806940063242307114284818886388494297016163785277448885149338803490323772473346788207731509992836162617367299523244372806558253324125053579539412513905401560558319411149384624530859457496835221029280361433519858978605328244034357615038825662332193072351090547277056252623697531238980386619368642662617307301877607382016006782558322222681026118467382560519321911253032646941415809783044771239832178170828086777118592630538692284597866035402336120518951941122533312967275958021933889869666287154142387902951213425034105760711123946920539375210034976674628826881044740370346970085431517357946657899739979599870758467743367981785558578822995797550806501245975170559313521431814925987749697377741202040637045582272008946759356903616742955270421319073659250797187799057097173284054025146690877138868858664450478563834379641010948451859008653603792146585760051852740309550125251655962694924115890345989818802907228037611415162846383637520486904593950298291467936250199213065634253884705481011679331055702048128092615851749704867095318743854048067950526358618309269115479764425326177296571230278645954952002437878975459506112480687997350867754054478813625181100438410235716124815325249376911370124518320250857614704302965319052750242195187459611034784701465554492448935459270280033267572037731651979111343717508297956859411988016951637820342870653835190221435268199058406990269490839628366845895594291372876014463613065252939583120038562265929167983674335092324605951324558587076508626288518476312558689972529880525121005582887491796870290932000558097929478193741172633216419042547553283159984444575392623207804081158468018518575081668290673578090678917912840504516949234566899418715258278844464661481118260078949184571046358882537179209002832945850464078570766607880754445730200589177199574660167304752212056563236298371505602379216602701018012790401304885507311059056955628380763097253664484223689685694951717557035500214148055739689862079350910642872818334674339378402384124720263836079905564502923614409866799554276864797477635136085820442270601630507767447844)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [276871759891869938404858907,305885979562621034836040732,2070083603224908504726619167773,11463802731668845588491253798429559196799867944,769327529750130863787931942024038969162678972274318377,308310325320560923475483690,154206675261193696308501428277889604651,295005647204103772118817836,295005056854223827994549294,259947093583189105867463729,2456305175609279303395256867890,166173459780896683451999504693614681139,28337297648655785630773,30911660040108546434440618560199737,295005499630151179220851771,226095842198148417166548028,295005499630151179220655167,85080734143396498348309954738367798337,769322778442393052300484929479230030538280435300572308,2416681425749801598933709659288,422943085733237878785239811865870952148893203056879704994567822490,15254075620891415865506705872919709,422945897874749480773439572549006367587401369528662586636075932862,1822441189131085194763027258560,257528946796050267701943519,307103759981456849305902359,257528356446190116398079259,2545513033014703918377827081500,301049538378357579942174007,51628377710592687136765744852142601019206468967585097283149112,232513542619168447166035370653904169854778359906314420199569192623047207689546,305885389230755488955800907,305894243776030252389768525,1377625202690157702019061817470090410073426,6302292201000083878991748534006354744392429555056797818253,37634672962157171809703,11463802731668845588486416619375447015507500466,2525627403647438611418224434611,270830672514492581113634229,307093872112330767941443001,31288920815652421901754,1263279692931679371526087973231215791349179,51629137990031078106575583790174922665162240793887789020749245,28383230043253684950088613850099838985651481050014145290880835721176423871,290168910637725959495097793,37339579102378276298179,304677643984753749980224964,2386991415808124235677608484294,302259497341767516307955143,11374741344233143026665970424520516869722545610,20528274684314352480884928457842124,3464754694839817213229553273725794223048528481665925006698242505055693,16876995224698504949186386939387342,308313423580830612897832399,297423793973223811311672785,280497946928776286155480530,31583672463447324007891,425574947808184233476791767,15603949493767832455890572645461640003213078078611815635645857636467178873706879000025,6302385000508270871242804748277464129745460457232601325022,85080734143383199721626390246577937888,3464749761139365838632036092449013273761282718801393855219085275176417,186110094350560027158496717833534414311,2476164204180808097878546816488,422944693210774456649839579333621201968979257481959508934431219181,425574948528828354851741166,213351479155282403686395988168559828466,769334106507357284087256438998713883151702673015315957,2357267558304716979222925647351,6302343101084856097534884335851499215624445310280448744952,51629137975063839749439582353321198270779476367366350421237241,127827554223298784621939343427987365395056801879683235837824772974725139234352611819396607]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 816069214420940117235452767872276404205150411671644075747959534685222473350241393896384389440764400258769542695128264260412497723774557753302107691554653269516403082053008505774945304549796963133656523723745663654909763374683438672239903168733085746570417316488621982253096819032884651920330657499826915728552362360575886543196034310107547483634399027981829657057423211344571686798485076961614919705073365325665993206409118543411577384992551791065693449955381256529091115647879013061362918071607960547910028781776936445934325697609360570402957111903636805157023508117078711172842745392335373149751356100334848147799713136612056599944185715308535730560106200112296982690827547736740366604736134930844196365729055689830189984318961408829980221144925002394951553510930203125349060421320777993667209918185745069377845796008638645072675097846660737103931647032472495643592288163878848004054437195961561244841202392154094257862596259071054020898252902388355590479992653221443330408300335737849372617227976502350303497085433885010358078869459420207750195035903879059810277283618260447465688329218371763117303869176787729528373609232831786816411613391202273555489641990895395270750587249670247674606979060979692288973327507572076283928629847970162537790544109491990319793980956029687678463666454079872260888684397520604663027421501228437632721044352776279081215269665451724944673866907137013750978495911962067557316294378202171622342864753194640513816243858050600150295052536096403897080501865560108422222338933031406038161611858531616980811949745472286683972579783473526494424925517108909787307179595904374800372525909044668376828550185238461105800624932025024463699007009402290581429832035974393371853655159956122995754506774527427793829895939788742534406906698194786949904054919413379198950991200940876478904782912203485885950155820263428708570201198164945608962392213862027003317057270734368012419965229092116839992687771488887299247329348823321778977654000487550655268997954935854580022113310252345554054943577251449897979656124340031964097268046407386778244245553337118031986118126288445427742893424248582952658176669641479484735092378427687319051733382775408956721601756648410452187206485295771269806248454916949702634454464725451966042073136678461906555833527840490138833255637039920416154177278831258944215301961875538233106717986059034726084769374075539376202166069478974823867119271428449533854679952299143594311942886036802647152730743968028681566055563305926970373854056445725487133162512537743466095484788869589885529901919325252669888314633569838358833687285452106032959117779596899757264764511039244442416762310809393545284765760546253193930491661242141067408358296145276087038765196552040781702233110428097540900423008400548371983662868586794150472099180761131205850287292317299653467185764155734476836869636292201817657051551587780189261176912544155067796713201444601725278825511396617241595743457897780690888616597639389526759154399947138846189489750972789311781927976478110250529341442299839900630626303281091970673735136406385100416529422945162204510072703786350691630006981721931864714243192636691231214107914784828689196756718207855359557443308672543023402187937680348968362051557487939471834078911671016072416799535661238)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [256320610803686895212600955,32026880723170248695569,163512407106055497607063043837954629395,10973240797101630572086985925557503430237101844,3464772801015604194021900595885177843858552284435978634868926822620978,34535710009978527063904,299844891680778949317238648,93912854890842784739985728568936596839735519485906,93912854890839459073798314573385237766606578917372,6302385000509653664453079143280178462389093936614562471935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1968686549462034570016918237980055387983229394905067833579172116530638483399115262647044376775384503169092142716397928219847719961365763661980360434688662542341317541335324784903822967151740642105691181895316167517835924614728550427724611380512836330492905421320811784956891511734266753619476301266278061620999510419260130782084936577731742448258010294231556259233895143363967016186369836885583235465654484346830314881185556126913739071078487202368454291488463431176173982018909179127358678193070950159068126402721549070609788856950988843120136595722402323714811883082258989957042219224208678078896763326309899684104136146453950790258466221725791244155462464018137367621832994057684209508420458710037053704611928581317567618095388826677026883228646431533163645635137372187200745168652997116520850309394351659269612564329331566052590292713868542383858793945203195167291836094909944537315867162471385065663102342290033776204475265612678286915245934030251270820015024161495691104548329113856390330735063464528576114186919078924153803952053791891041737739826176007553929733669798499125014522961093271080874299565396333536383639880316867255879925210485596525620639563534033417511200440691324392577914973257232872319545510234682686355695051161167511277508921699361551443886676641289941831635494526011617568466100072077234812862270146027775661207018419656167730319499619104962927475410454121479501928316247975339829436696814473302647117485496941788801717588887645077899403783210400290909925075722265735357643652343019794124451871271842285308109740540856980029371870049064093764488849265360618839069685716558303992733443149272400947457341787834007631682007183396713414041433311476018460592003729016499080130974163930019485382079154001375384284229039305395762346028257950784532405024865161147882153509011333467391542642385389161369278140755127718770286525661132205571415880169587907506086345082898011819201368701898832795394544382222057628504914480169079396569113978469892279461137055831781906480303663063920468573640221617737657499966238320827669695405764963209411493779850503671909069954254776078981852826693877093965322026240057463441657583331350204101707276724993097352433178751126251689502848591805374255950132383245725081643518732810921458375868855273035714432500483172690934326162739484555238363087256348302836051983653441404781526475753888801053108692197847620132117154287370938332588995059305325484326914821232942011361806327577055066974476015267705801035501974883090545877163415009508232759601553164218891244369121193188792974492398920649984017217168097120911741023675773454174542471040737344062080060521992806823406512458580574928884437180319198113186326529165917840092959102122849680871554669250972133728324799621697255338922198889860772521697282059954018109661109587642645496685789648662254944050706538695837106440)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3179143669062061910571241381892,270824769051853881242329109,93912854890848766265966760690364663971506781036773,93912854890839461588866627864647655626295813480678,19797890041791246993900453969010919,28383000808003960835697677081775324238964411780077768455256912354833735912,422945496777867321294646828173645515847710227309897797323416281322,305885831952613257985695979,6302322144246387788880777263361594791270600125425544470764,295009337021345648611598573,3723878399419406447471489753326,36749283285416058593520,17039076246625870066642097822867697,227305653713693358209016051,301050276248127125394170100,227305653569562776970371317,4288337944261762636881930428664,308303831273901293109584122,2060145021257951536877679354157,769331914254901287732879252325799609279233161367527777,6302292201000083878999724713396303922928508056302733631974,297422908529501675373437415,14848516575010090123745772657058283,83086648750900355681845256570205643253,3464754694839817213229553273725794223048528487711291974534336760652279,6302292201000083878993742943907475628282771669237619892728,18824057038719933631408865756586489,10304662507381364878620179015967228,51629088884306447268783042854792434561299128156387814059418109,37339579100173347758591]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 704912819109108901503149624835883106677594257759980381986397649347824334923186382618506751283496358356802740509946895787694626990503716950778483280136190065896111616880264281454312688086279090217570475243965179556492556798088964601733724548511237360113553288935362359743739448562181023023237428353697604724521056020447525115641749510914236371189427551176607049146978612646956278038925077717286307294593862798395520757487946829296377208515522171899606732596569209912388626850651712413107298251062102099991552058558964302449675442914250138376937166477212035606045286918501839391248640484394386936384461271119143241681848340076507493237682526242285472354769424093694503866598749328094146427550605961957009059654643250031583221111700240638550175180707585913345377262606525043590565063232963073177894398775539283355020477490873889889876031564515066863264152621049627645701843344249771555400672830362254991780202486498886078304186744111458129601917514334470162358135137855319511973802341136062429356422147220422471853000941730764800063161546472122318421648729408061753070065406902427035030930402964110365611309467300191897256051339233612328506358464505898026068867437570285054906656957473886676846748109296270806962440225145562818757311212723262079753888953445352544669261274897726529118012692409788409327010288776532294216693562769667370636237777932233357569408843705506530844342544094593795524637355138536363127780869939849688122814496119846371155842193351409068059243041473334359149125236770315447961391819395470648408800156318902343110764982303286313291718852528823651282230509399141212937248315941515803426736036389164566613791230439177764835353847137971021844256912241965235016018865857496813203513881736675107202122971804867123008838022327531504653724222970280328482817858288525552385903469028556656330393701621569374880603230499461991903651856137342133707927731736375806544036645193301681259140105637461373273695829195411245345438690674206160132323155894084061085154354963986303323789792584971346042109777551509405219604245362709573584202044868329599951198436464084587988963792056858561580822872456559739250434127023974504170016257837388637141638714614443596641721397323751404642335117889998023852835549185864006000353820034691841824425602780680695969419245190729703471588638050580702809045222817634148170029978944180470031328204104080959340200172507461997221645092809222358369598030834498031248922688069891943794566709907869142345177426487246235376443278219039798657233374063754686027425044152391197591290560511246695325856292367652317495330803912060116058298410090106026724443306565976320811423961466045640154425500317979916902995264071075530712563549005616543401148227628260547464346935406306978432095868329977033205755348237591664329946250809771527172455408678370208489083058813195089866678968674187686773749389859329257353096717879552824535073072106195336808879884168453731599866169947760758275546046482945446971913910633544)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15603719709787979113956653108794827731331363967060749048199739627215274691823159943696,2179031998089119331102979891734,494463352555142944209478275,226096285172231957805474436,305892915628477941418533509,84415795567515961472821507958223413905,93912765622524450502485563445544222546261058396824,85080734143383199721572292067951682202,93911471977831183060910447596124707212929445143195,93912765595280593095190119142365613161754968859292,226096285136198762739933859,2525623776427347999349089084093,11463889865222830969114799708594343788704047827,37634745028553745441553,93912765595280593095190104632598419587959960642322,422939670205175293389849615920343603662535283725586291719574659860,126291913823769722112944677404126487511,93911471977831183060880722522759360417552343999448,10304424831359697113836380519375838,93912765595280593095190104632598419587958885819361,769334106507357284087256438992665563966011122832909282,422945897874749480773394960169573321412837903786131614656830350335]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 620228229701371678356950991600779586874660765311695833101488459003724542043070368293952824513962843559057837692153089156175998003440246222134871277771542930170187863369650573504173764343874026735370821543503448030396663278739104316101387886071229041798325413787589824254348177470819653970855535370048943876802405459734275351707919817185672222661220067979087051781782891549513496626250244127376501306189184121551923787185639672536732712292501165360834165555796532216894535124618913958406600329653654443708243908917953270143440531260227740182063059398679934691668624755926227339953438031116071778880358246171088590072608865573770809848157096348401599727582191642832592145491065229476464831919013811341331158088413366797649009196921245812424860131250092008626295595699927878774151673119025409857572916312461684975532633709052813123394107065716255968237597120034025056757923641816678909788255074724026810214481071335257399977338607102394283655689344761751524435319534940683958436475947585971645773773272594461707460297663716069577718278053463444413243991519184711197808006235938067466074592938500174327082413210093002036788921212643200495829264897121149052246321129847139782371732186170405111309128254605636348589566942703132548383354781246637923913647866000510543416350578317125087782998587713067861541495673871092551480472699348599034006094496205320015190984964184578822644341200626802556063819888544208041918970102419849760545678526912303160744606828557476671019911495160968620064662990673487135493218173603885206406924260426740011736519087226339680370973639514215616262025505807875860805080926587690669752386658494294014294992716077059047992100204885193021628499763049133872225450441692113239969266622296957406612791094238410238400912379464285788422267165624305402361118653827200414393952506620980579292057755876421659859621644773468674303088447347944413810848384654017688928605276574229294505538271853760145385488608275020116234108890998846119660468419197189057232578957360755816907958157619233927895829583906978604155082261440287023682030470851395126369128266599528866247155642335336490584780641036989734214526886146175955615844466530710478126645862488173158138915314834622784547332572469803038848143315428019205982437694708537637483281361924349322804749093664946555606169611384846980048500100426141602652728343802923615266286850922881683060607149713421139286621228596556915526850225042394323742470615187800044827619434485432084260564070311744270700220294903427011108158146828428540048389696331563268600750815337596346698563852020193209712676106830705618302705004621345048129588519398016860092740508972530816876088318980450820277858827321210503381445717730898027688626418799416516206473872582640193384398682212676573320846613789993803467226087592681813667075967481868316780577299242388230290190700623135132978957110083772047530596812326103803937960632178367738875704451181037015427291420044427987829582699376367107613686156661122212170983542)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93911471977831183060880724945923661940040119100455,93911471977832512613533724893881451267336868996140,6302352075799385086109040918395257143679068885573078098989,257528799168028090997449775,6302385000508270876689982210947747454217237441226248299735,6302307178469086275324217212092486943616865365811480765656,769322778442403943330068393187434371922653610421527769,769322778442393051635708553462863110089245188253033690,6302292201000083878999724469967774600951230468055809402075,422942081396894366037044374193619314830146590834187325058032346332,422942081396894366037044374197607079996665819620490149452565456093,422942081396894366037044374197607079996657354630995653023843493086,422939670205178287641329097608362130917973491903197224747312358623,34535439787401395217632,30107680711777067640033,422942081396894365671490520787680245148985189010979350893961684194,769322778442393051635384034899531505918113922717852899,6302292201000083878999724469967781858047923017983091549412,769322778442393051634734958185388721137497665069917413,6302343101084856097517603966218472227957618178060354594022,769328991251626625927042805338424370423970212619756775,769326798999170629572665440390053410301187533562979560,6302331123711912304837628249968392347363302292251993187561,6302343101084632986619779116021763977909011035187758507242,6302343101085123706459986333696170656576889958398426359019,769322778442403943330068393187434371922653610421527788,769322779022239652045476681056856046577544359216162029,769322778442393051634734878930626297066776077448520942,769322778442393051634897257076299191633058039852180719,6302292201000083878995736948279318020899707157177032778992,93912765595280593095190104632598419587959960642801,769322778442393051634734878935463180936855311558649074,769322778442393051634734958178131624444947737787770099,769331914254901287732879252322171060122178321256817909,166172485690399667443894345171471869174,51628672045519331747008123536896640966981627105984469043258615,51628623005672254773055203775668368605011518490125061292565752,6302343100719257506504997672268962626187462805168233653499,51628647525590677937409659601278647961258870353983964496274685,6302307178469086275324217212092477270882142875470995399934,6302292201000083884445572542293849988775440512289214833919,51628377749505533784527224381125643896962367447221362679358720,232140322929408911361877249,769330087377854624104231497716130164768403751341139202,3464721780932192936987859749411673118935207008354402501931317274617091,51628672045519331791631393334668823089373495837413958218949892,6302382007352917617553628267160637284788809783979480982789,51628868204948562580787439252820495200170376430211651316491526,769322779379051575221966770178180781355041518546855176,422943086027506954185023004116590726139331295544956243393799005449,51629015363443197534538233709680477272836017144606078274905354,34978161645170424456459,6302322144246387788880112324706492135771030574218542851341,1263279692931679371525645197321452721186062,15253956775020424180203468629648655,10973240797101630572086985925539460442811180304,6302292201000083884445572542293849990989049801134361027857,11463802731668845588486416323416821334117983570,36602159508052907959636,51629113404235101123004776587371164700474881031716169634456922,168827128519630905338234164238190519647,51628377710592687136700400663858828780003307115839298720769378,3464721778320796000451376596896412519436732369929330577787551813805411,9735180998358568421343855051337659497219267995283020326244,9539021569127734647473986631862419922306437264392355849574,79549735483021018723206115319015461284369662713986077213074791,422939670205175293023849682238331606495413417241513186195448014184,22828264234593452811222861566932791833436898403542558675746011298368050680789097260394,3464721778320796000451376596978084276885606045752764773780018192196972,28383000808003960835697677082355263414124751341505061437507962153207080302,81960142549409504136519058457527294323463163704927457706780015,422939670205175293023849682238332012183234078641817107911228532080,3464721778320796000451376596896401884476713455011094031217775601657202,2416734624242149630103517406582,2525685431496448285460685858168,34535439787402737395065,93911471977831183060999579279249213277778004419973,287758586387105632583099782,168827128519630905338234104844697478535,25962752060549764190501019967268278,748378731548155945006366071413098207939578939913446843,51629088884306447268783042854792404842274966628138278427698620,769322779334450084824905405038353593637497766692529600,422939670205175293023849682238331849923954832167182355027075540418,51628794684085313381787740121389044231219378681397208918795715,51628794645162601018116792204658812991716316605114243731432901,422939670695588833339826574261662951374005048784856835916920268262,3464771152296778414551755507529797503191773103300834330207095033701869,769322779646660518269272784129767573882178898256078319,2179012655275465051884344223217,11463966107749828994833234337730683044087080447]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 257957459802694156669731366991163806886480904948578224453522525395486429481928790561096617026889421750516043239530044797975975961759044477762505097721008855444878081468682365872836671297834784557321967611198761294236593885199455408518668767272499245508740112269216353351785715917906315935919444615728212644380294283478107076240472879844882340004004758894100662980869581431063403178824431179787019084924011320004643129599787363862921525920447971906224864325508094504189632609838675154416811316977634991407953604489510773217016824039719472556546311141463198671862739521671957943585591947354109749686757235660259202188915793573887889559532126782458651395152753263262107392862150091952256451441464818988818015581323085487711216134446563247862780608800109344799508056293915764790488974014488763069586264885521523604593375992790979265084971507650994937263898609711193081143435157420810859222361934704064956315360182501604638255597788847740411085115253209917698407455601763421049155278191301093769731423827657221410197840296762473740790711456773706481950529127890161164149161839818028568775409413724685265841345576453562689495615552030528192420632148511350266333496436141625642940585202703181783330501700203536932060515349965967450046811405958283809163180799056172796740523920940588648674008061793413663400809705542241987310984514318889278415198502320191196680839395977859437573885359744877401350851493910735572938790507883359338892944400263225547280545909807641686883802066704556931934875004611070300978152861507021255659477754054270299143643531189373436919987751493018500351213269836764848528911220247864652527879055507095652646545502851981342238431386338374777723267198613934183327900303086629553071211351361064890880209715316051741711279915382056917932691762631977612211677082994418501479141231017721546754165190074754196686000489883588189571223547793083619116134507487905087658795743285995597739833227601289420489284439441632083981582815830977467864682294026994666717761575341570082275853540622418616929322616495622331347855309722368959657183410740531464182962964661120170843067184707949425239515688584450452443553659006750496604566995279127242222456370779157982328074025067310516364927718710214294131576056219744354247078226170347939091012784574186622913037788328947192133777769464052847878969827466728891318454629939437356491870744727547896317852007976620443322889776584441224236227688274944338048336930785545820201976464521882757306367658794435770405120023798634052416647764462195333097013864799890942699228304674691966672676221181952242378101211576149019648829840994998241425213136708856585183659509906313003595760519866541056830151783097121119740270459582452552138231504795912893002931663049073092561877736115671879124188212548493190304701923385704614035050997229676513107772556962550850882175513212591494394843111820817171467385506698484297454315730512006172496084922593083682703928665614637647341411061664076083942331641786153129224858753060939625396854362774874978306876682461524395655956520468769826909856042568724962385591575580812848247217321074773170855199296868903148769556386782493667298815146958985834451252641306664663339144847694343225441553011383280481054552514662641864876280065531041071048838408089061980348755437925544102496)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11463966063881572992269134549867836520137369089,422939670891748262936214174314881005696028339970128219630434788869,422941277927872236176397389412643914877100175926417787720652039687,291380788044465580995552776,3783299521305050683868794791433,304677643984509655982712339,302267762221753456221333012,287759176754973586400716309,308303683645916501410686486,284125610047548080298370583,168167463479201757094460115618180507161,15578713042182827142124938488063515,3486192698523052831414101714460,19960010633063415109118804873717277,10973240797101630611707111811769702385456686622,696981374102783355931824569079836967970335,2387036148129485328607315797545,422939670205178287641329124830951484523711419663349148344321844779,51628794645170639500151343556726100521439894325311349485872732,3464721778320820532357767655353705677256878918024750402074756932445879,769334106507357284752195094102577864972065711125571257,769322778442393051634734928467572600417624719734613812,46773628239752292383868226116718351374027879917367,51628524925950331847997950540152981559715044237821254911534906,3783299521305122719464814520124,305895129976396709213677373,6302292208673190504218350807674671348842268223888069764929,36602375933722696132424,769322778442393051635708553459236333297065989122565962,3464738239794881534281370380121679112743195282123415666809122172708683,275668147256842928113231693,769324972122243753977886153944088018520727887046518608,769322778442393051635708553462863110701866681118238545,93912497986343528045383368948494476499365840299859,769322779379051575886905306445846654633399105776527189,1812561849104189969186604656470,36454063258862667704151,6302379020410953591059081517783897454909217590985033525084,769326433623902865610743289260414136586237296705283933,3464754694839817216223804753207479582470685914454754668460565916297060,6302292201000083878999724469967774602869691851721602770790,6302292201000128502269523215745179309406058639023494408039,51628868204948562625405263203493946521024984536173829139212139,6302292209038922752699501972746778575347432238619410311020,51628868204948562625405263868270322547063605915190033426687855,6302379015660493276113309609738898550549394679702454806431,422939670205175293023938950583251539904499784627440299770261546954,127827432739790443407974032629327015700615558487615152430172658512075179168674359425640404,15603942085785568513004745066311887631517566690924094049837349035628350255910835988450,127827432643413426907395213977972562439020024364787406101390945819343767568693684993796095]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 74409596285180404998971738732403967417333253726702287881132972886521051149274114548896217419097400681945342684954302348991070921045580290605920991964143604672960638461537311897682910143735112708450310124224237433248546460276014772636038311715072950536911200442294168456410383165680036641108174820580629526381003795144517597941247398342406274686501639569780919070337826209363862834869844597804292000039108881742096564492269220221830552106873109379745937059090064175732694143339971700301073371227266417025901081463800717617962149425681438496457853922809154219633828843527788637067288883563939514326735764047818714992352875976605758266395787482618015954935018521506358985708954788525328203621362498229473777612146144442538407187324793147196380940064838114097952462437890331275510971270709337951534798922991262924420129715562865330994087766761286412106076752783887305111531130452041216054174214320820658396996114522248529132903475268358739103390317908985417104111188844498934172775969266849340650214964427924908423632261407767567885872808120644099309733591034315871100232219658707143716644671756371539470435876393262851601239224539477019399783859883209766736180003392646157332741385219061723862513233511018086303639265411473621673530049050244335672969286899410642733130081113348534923832165421327967127077274751717874957656688442448500547946839768930427704052535504493800122999296423887064450203692538857508697530431395690556719636970098548305732061422704929922763517058399135283178990925520875642457158974410664169238141531287292420791071201555471871313090514381916112186003203757931870525555762174848272348429716865923417539604530600367866923201060588840027441551337339886861884538332529202743096889888949854057890881759309967702742243719413546819237646508906769403881753053729806559068525365907086817491686746583864270353740967970404252931794693056367474797906722846137086720154473618055082553602549858426805044186932455201456812383000208826051758265493579520818273501861822048396978980723411644102595578441128787985828552556448199154120666529719099205441929388750026678106846408989493326749217884217673418383538446829322859879410152537114248407641386743139423343917724409164261654908266873344328073264939809675071672982298670198218182372394172529789610871335331694027777500843442780331567335301713262090841040614045319672255911001123301955403170603458042491588336559199216645547919315830548343742443242723322017791452786289476862064190415430334183837670047956763745073279520465939228880550974153844565710134875934151915274368127834572093057425006917720812873009393895163527540259677622327452929845067531772586551544941664925662536827109286889148186119905092776410006715717568821611095000685874129663467630825505738896156352797648088669994536821111629624977697537212345907650039887914486817086108920956728797871503716297636455901190050452804470051483115967769523420251687583088208336845801074060761295305830380211015633823540926273652572608657229138962791177870702254186623836661109334166333331431156555774422475660791238624653040032341023135963664752637)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6302343101084633057398511435576964378290929380995546490941,6302292201000083878991748128308603954650117558900640983160,769333376202727769775879593858361308028221354635700348,6302379018949095141805002109609948050700572197545005295741,6302322144247146155791607699293942334709207327131567401086,769322778442393051634734898757012542651793745407387775,2179001770811017847710026999961,5709682305021128614982271691762444252172265626,769333375756538618635797337150252157303553087320631473,4288397186349830670736786532530,6302352075799385086109040999544717107795850252263152167092,769330087377854624769170033983796038046761338570811573,6302379021506499825436921363703097845531308019460995295414,6302367043404455785027528094666816859369388919685528168635,6302367043769831216152282606801364426893637858123930937533,769322778442393051634734878943921381182855884145699227,19489302076080480970580036414579868713376190889882287433027776676750956301773618260393,6302343096333325319594334580202742497029867144495901583786,51628794645162601018122238051757543793257415576840432065849771,51628794645162601018116792204658812984462172094309595390159277,3464754697251205202491334270113744905820593515084164833987471007295920,36749301304219056875953,28383000808004563560117803771596952218907385446248188658907914335459486132,3909590726132738491,307104350277328781467855292,93911472146627188519960659927340930008030478215613,6302352075799385086109040918395257143679807607855509678526,769328991653214282017765751273586167470540952844904895,32470161148235592411585,302259497341767511475595714,297423793991242603572079043,422939670744652637717550337016028444721184280922266265822180944324,2297874244812247170029719923141,422939670891811120660134139119820229587871691959253179323196385736,51629088884314120375419152511200521646020596870388504457390541,93911471977831183060979772238325048928237528558031,28383270473299252065062153482648926173965700340378352272533385468727011796,769322778442393051634734928467573633741537622130698709,127825671862583124901532902267247228775066533618330436257007351399772128114521734308997591,1399400618313333858534521232603838007618010,93911471977831183060880722527334152947832313358811,11463966063881572992269134549813804322946427357,19428593700340731613645794799886312736415519407010657875728203168019368271237692238318,422939670205178287641329124830285978099756498236363295418775513583,64939404748051690646739768677366155601443892429540117621312110287371447347619778400415150950780216903716418923007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1004978427628817086909730683687522531007473548668905640390015236168786977955021839540477334888842353645063706521393872053132090206262898082294906283748369321802029407739989014829229884678892674311649078989928087932879597582945869399213299860827358578109319228703890638616651943663244708554644643667928195742453242749207009836818572407625524510727849380473389461743550739044911417162643520709416264112247935357108725528310821946032345361787931501467474888382167487877549869672146792846789146698153222395775549772378538882912024730614130794673503754790664936442265999715752127875881472769274491797875151466684546056629269002559701078296051188584543751526071921209304622886304414907268415545586702431841080179581627320626064348286536589306891636089170895530499801459913608935376423595148187136393672958020882182578299533037300470449809194528561337576759222204184917595688354195932902392901434732284869550422136715089199755601400594507840488190348832894723175058053558965531059794891857832272944025895416893809768631489828121833897034284957361546681457032822592689010785605616388446635284170158581299785719573073542460592442756265460726878436511136827841167442838707012519873322940490334762103238388269699234214444958557790951997851114345192740363229925820558044054218410936940891735279026624685187715135935947706211274351153251184921451381653637772889591473074685637208295071980782056631543374675672563822114500778012033574887903740982756847100242984561407492296229738348869544490056920570599216018331462450580430377926034331359277919101315498473180660996431105264814796305453825630173672273949407063843490220259044314768546506838728197730649198615784852663337107009180195134441705285384298586164651513975377350548638383840032366438881996083895546426744136427373923391007042424413580409926180213516454123593079506490959457401428732946641623853257425891810098642446886257120671712726270231956411049475864372047422042488769045282635367452554857021563070321156927159171400059877174737917698220921389780478446931982127979690143641577447914567571079670388373574609379447366014622482742035228580705876606889861618915482881735186400012649410203550760777893971926919057240115644001928503842292311496408067473960658314546404812707194666760914028980511244631389509450411515437257993198226535308280300211848406047040605290135371036003599909518328211598593413233079643148762423179353427141999693007197836864384174781007155141633964426179268938434637373773440769394185307459845200970088708698903827462299548152363088213731440237663545914693508867782740165384162490677185793982106155871962306329433429777115426618982616896853998679111204420406736465367374308389593488633141478433959855504259727640891906613721135578695388262710576999693370398099782784268574603147666238611277340946833202500759457849677640017733268319669070910613686479491018074705460888934146157128716950842231198403308755062451357665831688924143449765024522262222065755897682376208372526115434965444406904992711573672)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11463851756923402011420886476553669021546457649,769322778442393051634734878943921381110798290107771462,84416120086082913803378940003683936843,769326433623919205145881475338781806634525792840985164,769322778442393051634734878943923152916963690208307794,84416120086082918526285916394553649750,2060180081139954184440602864216,769322778442393051634734878943921380948642312559012441,10385851615280202795499763614624349,93912587189319004850204986855733771987570595736160,6302292201000083878991748534006363207906184525588756441697,6302298199003026514256686795047693740070757810039560612455,6302310171625420789027377012583165984201223513821796379244,769322779379051575221966651327474529887897412401637997,232516745811372702436936734968990476903647932156000470877115933379916811479756,93911472070399950645683089363926288481346769267405,11463884426689082413083210706323596591855446734,11463884420706339487474870178031027985516735183,11463884429347538404653042452131210712416135888,11463873531669218764068552876317376705124248273,6302334121253554731599174206620890434285488407132937792210,769327529973170974904688920999312079350993238950685395,93911471977831183060959965197696122423925410114260,769327529750060077079838724291062030743850366354598613,769327530240779917287056398697740698622773577022450390,11463938871867789763237364846260785674769279703,93912854879957736682503052485727320823099777755865,93912854879955078226511482653981513208979217066714,11463971552267294131179016059261169727321025243,11463960660573096669578353485466117790177569500,93912141234325998869447692937916550705588639247069,93911472070397292189691519532180480867226208578270,11463884420704960234099383704304814521707014879,11463802731668845588496089501671962528200665824,769333375979731208820156826151208762771085908298574561,769327164374579962298394971489710309195620346829744866,51629138002005526485812761000288114840363569079840167891184355,51628377776443931963815872816554693535129995037245699645909733,11463971536316558181760025584415485003956890342,11463971532990891994346030033056411875016321767,11463971542298084162792147012482616775218440936,6302292201000083878999725037914864841551827057302899534569,11463971549608838139609184313453555606760336107,769327529750130855812158279491462412662196174142581485,769333376336532238973221339030201808308400933251066606,6302292201000083878999725037914857587407316252654558259951,6302292204288685592226307803015110907142168218419446033136,769322778442393051635302905269581151599959674497673969,93911873565487273783905900359493168994665635261170,422939670916331049314032984129998424508547432448908811320664795891,6302292201000083878996401399958505273591883917800250813172,769322778442393051634734938371093947952522227285764853,6302292201000083878991748696325065995003744591652014271222,93912854798261387217682670775767468866461806897979,769333010381129285910067786231462567958095106799840060,51629088908265210635398131399518961744324349699446247374728001,6302379014198501022390033184358138005191720553738776357699,3179183572322485750744373570373,6302292205750187229556545539244098855814631988471967394631,51628377770457621257303040639665242553915081181582791531572040,6302304185313733021635040730945939864392743863524177226569,3464767858876275785872141992960944029364381139871858222807004782013259,769333010381129285910067786230253641922175750894463820,93911471977831183060940158157068295061809455704914,93912810196770990156436387704035217218205648169812,422944090069473636479350294749117907173244494944924786849519774549,769324241371305300492558564120043548464113283140692822,6302385000509118326786927410180578177343206782565904296921,769334107131952390169443701908484047831882773248093150,6302385000509163031725157857385831515454988449136873057265,4716004357744638630282541046187641115049881351001563952839637378809753576003131151621789443726061886233652223]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3845484507746343565769683406316352381063112197923472579187302511752653937690427831127961784792119933919027116727334199708878361512657931978882883816424362837645013561514399377624630165427918116735459238489008258898025278966745643152659357431973716395105584040346014016596753262520990272458595895114372296488436116599819290995175811545606827590660785426713813437406199654531998354335784429205747747083211716939453399324848003753738245268101055082715152369925898772864094719716375693957246868277726559255091177465413872867587915263489223970079639221847011215929500283562187322443127927982355207268457317763167683533507435534709427847204045018253379886992393115294070833442899562282094543749540949945817062629340359785616105251738661068906095391304059162898065690056386028675348890982216967311317524673729961154650825000341448314859963332929103095303188779416848936967009767485467249543885348361644008133873803324265757797909272122626393904201661920523245885857744786385217013088512879159565796582415133528004858133574482750317714313983132500566848602527256762252913438405581034200033969550965356118799687550349343859421987298880929767361735831335051406228745123840365594112624398301470662016926850788040775849675083241195851528641959917339629268307153904499228598825699455649359256056201533856022858685713708883048917418171334866231321228149361624554381526039351526469022392360738655299585577741638237953103827491909630867281080144567259714684474404757378274079107750943357783939157105313200503434499754542797267599835033201774512685647045781684382367492004111131303937306716429989153467682630118623107214163576327185399288956580238760321479649189246104972863354370959348253994606260711790139054743796412090105098502770009121856370182258455948958002719353654345295298779567147410141404373151539307928476732534530045512049640057771141831933979073213530037350031121308169725869030274715542275621781816243300179427279330119162657714515262056475330292013961941993201714131099183110483557381435362846792481839267880884793357128744666809448488185399519714610872548926911563820819785260433923566983812823935197000568369005116910239868226887176123062405039712153563117813438102845095697323866841719752165509080955034937671191608693359929247889996872814683837241178163050171971646163097184887431578234365839244880149123344869505206180616491500773794209872422697033559584566780418531174006097555441444522474796478360761339737126072640137672013963553772722867877270927050487581037782661656479365129441710103201001264972246597975974663006815931862137977897504510156977273971736594348375299182200531832237346443975904505119213291797613189708719736743213087858028303316211641927126571071097158852180461171189563605864945340829071894853749420098914393899122751927311229811556923943227024443135631358728423124654521692648624322868188285583883389494164092192319319935436675349938611564127777191446768091834210093011481823644363913787246819895615033318665234263835284486096335159073493850217077381803181950629236949774146988234612962199352184632528249510118415218206696637749422048731420684733998415292529881608205114154423815494963716255310181800852115599619376830269)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [769323510620486635041099462284885615180621134280535294,15173064852527202651081277008620871,422942081396957223760964339002545817051246682046598054732918697294,2297839181240535307601554091343,11463802731668845588486416323669095481018166608,769322778442393051634734878895557412386470205347310929,28383000808003960835718633556117283106744393649949315701474842232883522898,769322778442393051635221775622703473146343062118870363,769322778442393051634734968081654890207041730509024611,51628672045519331791631393334668823096630592529963885501099364,51628623005662024038564648093287863655452629563855034528312681,28558900504329010891244407591284074,769333375756538618635878605466967893186564667263429997,6302292201000083878991748128031305385850030241140924755418,302259202175839142352334299,85080896392756504340557594810496364000,3464769508399159137604703940378350014316300962229158529989033980079585,6302334121253554731599174206620890433252254539834810052093,11463802731668845588486416619375447014164934142,769324241371305300492558564120043105832353894937931263]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 41272620999526950691052954500235796675692510503083489756334316075362766146538329070765870931916123246476331546705590316671839392216889264658405078708282014797234280917242876203600815447909873910532505790811370906114615995090626556630513083401314756655680253840535082390692941904264063575066232759670173911444104849260905311843112256186976748860204093570202321594579669286322099150044534506220147205363118176269152302666044917927983992556966488548116225381022858278983366639672259355861733565554944273847455422649336638119859802889437144797307782873949746863030945748227794027485091834418015290861195935004270776418057877896495307333194746283061729646724636059768393724349683975634310800063060095222926558988056707421436231543653399764492768117922316543161634254942578259801807683323632783335671726805367840195333471324992853970373634493339404458075531029049787380095130012002890237142998666171020515453861529308008041522592194636048842947814532244601257031987141669253782357531269318254107598643092977205815570672858957900348797262524133378314458029095613790658381373181044125661116388005150911671125520751787205627062155390530556158032280868190413167542673388877055582600880099031741994449219668874687736434978960115428062069399592064145685599020198463490136030433571062693267131391442696840852579626520784023267902196558030968142903036269209705133069667637188298567321720346729244488114265904359487531362830897599186925226295853077784080802267786676708954074909626032045171153276375479675209011555322378891842627322753781670886213012761821503086188794888941437064600247214030995175644083989551056056363872245934981243906772698448721655821069822881995604376509525556261584367866065803136434067834323157959952097400162920192781916628630282745905900201411389946273593164253571216858331479326105485821023024976537102132729397335613271391142096145866201528072106580002257763315154457076989354722263675829614365354939554409359859261986492894054569291289081403909193482141934456888991977136015958892384455642768678777505616677418473509660765827427310296527000493969041183920339604819824753304480189480335811377485519203781188036419562490261611479938724299998456493888416810193763425149590385052276314870495584144797913253574262144518247395386888992897833813936602538634391591131441584112737124456673321317611420829242420079091105507072626775099192962791251314088670343948801717963805736930565776559998461045281021844595141081241466136918685609702157552747251939967640938598394841522269386549861336034043635350123713336209658828000927221850904263382935502858315818513651777793532247402426406724551007097652034649720031973542238394301389436349733605006875954297626973384257952756147472043328631302496062351043438353591876146098498974141863544832705320216554863707175945399920463641252210225288639990289766323424348124826493627752049898432021445149884178562797420429960954644039760087653585)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [769333010381129285910067786229039846306372795090873857,93911471977831183060880722522611786491354168962563,93911471977831183060930254636753831875625167891974,769322778442393051635627423814770455176089099392036360,1904750941136227919184161756441687233309408814690166640558835333599968285959171602,6302292201000128502269523215745179308667576254582247140884,51628966284670485728884814239566013187992331407781577935302165,33797822252425529306646,769322778442393051634734938371093947357915132930043416,6302292201000128502270187992061784226141811459626661850650,1257898210547538438770956185115,628634369274411300790334928137572968845144139783838746743055592989,6302337113678067963631470876518922915362499016441636466207,310731128745075759460101664,259946060457370807347818018,769322778442393051634734878913698236269045468303207971,769322778442393051634734878895557412188285431584697894,28383000808003960835697677082444515400232576361741554833440452146965261864,341072270832590860794322114460483548114481824613806409105816286956729246723631,628634369274411300790334928137573050024289275334411216686100524592,579269232554775119525685852660852453596597843500689002967430606385,628634369274411300790334928137573050024301364887575124172105592370,28383000808003960835697677082444537178304059341417297746547496576902540852,93911471977831183060880722521430348191707788750389,93911471977831183060880722521430348191707788750391,51628377710592687136760298339455950180776720295258047760314144,422941277927953053197946090157887193318604916217679914183811149644,1904772655686721451979071146713818689752697349452482773392421699207259343151181648,4715999877707874346316248665351068621713667242506638265947745707083347700250621212766889242090857400531693439,15603823495689049887683389685045214963178345687659106007766624820455872988269302263705,15603934672379084782336255162671594593370743581638117550552506321831953753212355620775,51628721121309120361173319491312036456046792860853506354458537,2794064042660584331627086761660281226153835107236545492349986132837786248024731562,95651841221535681032930991547305314283026785431768742772890936885222523144325599839949421663727883725814463924685445527832769994377579737056,63135724044473183469488820476388035795896670955242421161975141003143141732029244051995529382425610341899232620522,575683578387889638494122815699398901322382995282031629534945001671324151481801717553327116581441277014000,42992439370002041530763720635680388463093140347362814831869534957096698312223555543267918575295374104893208014847]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 90780096048511679499955880021716880485785408065197664201049095253358508775379182537037297326740180521721413014607049666801006864144453016067858643825635859433816334731472047745374685019335335417872208474266289431525498400709451766334065977485721592994723820790010010136903147105672666901381080930050671737817136798577350988131542812513605346647568213569638354317660619265197844884846283511879646168179275168744094643244089607412275210009014541930309335045723770363821851890984881064121559290771277889073458345557821192077368929115649758131177279872354132834077507694797752898762872043917321276499920681864693478683929059475174094736580408301101257370519105024727238703608781960840658454196899736939812855650595269069913493693038831617015333818701001473938979830431257411120333033859299427462970042641471477683858947162526594312099021126718665932388248884967466766894166074463590640530407024379264734929377436293583110156159100462098817470969332675312581207951187412813776535496815234879409248800683248613129698365581828972970395415530567189078095704738474616034736575484989622723572353640215866905448654192268024864925424313790670130343868979651781999976948600305757530525374945323740603427873215935818512800366462775883226560401615377534110702173077534999462530950599668817291742807275328319388158299859286865612142120854255913418862630329051710989629257551359929147979463292576709317543973908582904071152337569713409039094327006506260372401187997251533808913766984981340821619237125260086123053559423422206512197653106170679966604828843342579107083393417369102546899218393483832592839292241993946339794773673125258947103030321378004129860346043343257930022190585567736890081477761250937635310092922001133979757774537294477543902278644564335047266060596056252927587515294788081885633174488591247996077342805424307399910338398910551301297996154886231849907491598351824717243658007103205676853649674120792377407401858567926920000102121520931569588089732271824548084890355376557712342475027275201759635734939915945483449325892402521587900024808478512340256118812382141658161970838754124169229102216230454912032749423735477681545416421338046632714761908607237684988739396012131772116533870993430626181550364480997420664201964353426859630151211203615371910073102677476853957254964757629659940583310364315563668615095740113697580223114249829591707409924294091378049596290301837431675028824862367741627401861925532621153442250353237450965421336460349162654298541864201747769048793975265392929335010519413365936904762959080489164578696844562450499949970241077662084189094697116879370795956878953950893567806825497693153828609521587970630675004249407360312420278891095430418952591273592346883309665484829869678841951616546280492876255245651863377504984836384579315262799642150510057714807697927864168689511499096958345991675450529434015967884137451942962425731871152553703285426572936644593938336256297851143635383826501080756202616649353340785680900573712899270445925476591064948418808510)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6302292201000083878999724875655580758193250167591403794674,11463802731668845588486416323416790547792409086,769330452753263956829960929787841017524964499960115711]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 145709326057257360415606514981603711256911466522909363487567034012265976414457256164870417900094034894255040377478234766444012535123903177703029571100788693718750410850432867519361424211933406846723034703558576090083637741473680641480371201819302023741730471737513779503251553069308100478082898930509613249640887872146431649727516380548933951474950328377848034492788406050912007689342193087477588232106654215508022373255167837616309124648306948524924029429959772656009584520977577630458233422952937958221052947466379678236715565713065028455437819694206829009846932670139419036745069416509967246476033300887418928470686961178914825678847882157928135709919332676503850980574954306650067582711577251100060576009375543109557467263125660124173234755378160378506028920953375233851407509443801387132696919070316924951747651338927569756046258525269094474436312832941883674090454142126412346404122495655742380701725439498285228304915162533143197597157813717871907855476473478167313620937311981683562255463719029018606836510369420385785639730034841703847789818662765415080611762192880213631259071515535278515035965859812006449976578300151065075837119789553950336403465607351728185269585606256674117713955647753322151427236502292915459891168179416975912631681760154843623533651396364038661815036466211238283946887438253341084086186206531047809255918544434636780644202426891317668820757376992922332425852324741026251440422950547958958987405122993541143266142164132731802714156463839665411327559963365737580659635480018522404386157723443460054532416692984304537127258664829414674140701973005758613649001183314597325288827282860073963553082817550069631874972566898886435990055652357126096793581989135276495999806003760726075554626516972101846681664310093177944709325195044101287731914256514756774432274187952998596732168182191438954265637038788335952031576710179453830756439872557918126755055748816830432539964848772174259774300729649953548997011475066816060497354098071777086132099472866018070152342651053813278781738681706427150225357235546460805982938152699386095022183607524423033538656939427163760767073603646044641520430536554288490417394446126970693302301738661280103651463780794658396538593984767050307638098116104030293910176695543882313494910663664909581711871362963874140107743069488929298292325628550074036517247232346355500338974044062702788456151794806681161622903249413316980769719146028830463437242482750065705688711106139754958239752130535683849955813604685027570955700005253323706919562463746094670554515985083304321040291745862705894347085078921216230221810569909773424651145622240358805888604302610305562147290870912565442595333325368496173812246206067838074032499122215579073138222022122686565266089570363356226033735155353502)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1399389981893169627500783242604585199874593]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 34 s17 12800 (Replay.Compact.unpack 34 12800 18117599479928025386735113787156392430721451352895715411394182320433380822985519331337923448350904942767038174600916169332306004038798033274694461913952954113322791421769086543355800136550568955522461747569153968586241514793)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520778131689458798460220786801177334456184318938500795727872 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12833
  rw [show get s18 12833 = 231584178501592337520778131689458798460220786801177334456184318938500795727872 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have bit9 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520778131689458798460220786801177334456184318938500795727872 : Nat).testBit i → i=40 ∨ i=52 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520778131689458798460220786801177334456184318938500795727872 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520778131689458798460220786801177334456184318938500795727872 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520778131689458798460220786801177334456184318938500795727872 : Nat).testBit i.val → i.val=40 ∨ i.val=52 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
