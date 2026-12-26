import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 77524764762243)))))) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 81000833945388945089052676)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (leaf 88520417992841))) (.fork (.fork (leaf 97316511015049) (leaf 114908697059465)) (.fork (leaf 114909770817679) (.fork (leaf 88520417976457) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 46732801122323)) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (.fork (leaf 7822230220957885309060) (leaf 1237015))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 118207768879251) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019)))))) (.fork (.fork (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715631349911) (leaf 101715094462601))) (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 6789122479188201341064)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (.fork (leaf 1269787) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 50031738707987)))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (.fork (leaf 8043618171440365453450) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (.fork (leaf 122608365609119) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122606218043535) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140077751713934)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 88521357598865) (leaf 8265006124671624773784))))) (.fork (.fork (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)) (.fork (leaf 1335331) (leaf 23641983311875))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412526040113556504708) (.fork (leaf 8412526040113757855876) (leaf 1368103))))) (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 101716168335525)) (.fork (leaf 92919941079177) (leaf 101716705222823))) (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))) (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523))))) (.fork (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 26941055131685)))))) (.fork (.fork (.fork (.fork (leaf 59926672416811) (leaf 24741897609229)) (.fork (leaf 59926403964965) (leaf 33538393350181))) (.fork (.fork (leaf 59926672416805) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915728511147))))) (.fork (.fork (.fork (leaf 103915460059301) (leaf 103915460059277)) (.fork (leaf 130304812884139) (leaf 130304007577765))) (.fork (.fork (leaf 130304812916909) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 34637904994347) (leaf 61026184060971))) (.fork (.fork (leaf 34637904994343) (leaf 61026049810447)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 131403384971431) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 97318524526761) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030800529) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878437923) (.fork (leaf 63225878437907) (leaf 133602945179827)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 31339638464533)) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 1499191) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953542169)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))))) (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 103916399583387)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 68723839311931) (leaf 33539064504365))) (.fork (.fork (leaf 68723570860085) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401697948)) (.fork (leaf 9298023808194401632412) (.fork (leaf 9298023808193998979228) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 105015911309487)))))) (.fork (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 9371810785588751483038))))) (.fork (.fork (.fork (leaf 35738221944865) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55531042086981)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198)))))) (.fork (.fork (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 48933703852103))) (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 7181279307))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (.fork (leaf 51132458688581) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 100344827939109294114897932) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 1712209))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (.fork (leaf 132505178546321) (leaf 8265082710607389065360)) (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63227623530515)))))) (.fork (.fork (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981))))) (.fork (.fork (.fork (leaf 48933972254741) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510330785989) (leaf 117112149942421)) (.fork (leaf 121510599237829) (leaf 119311307415701))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 136903762043093)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)))) (.fork (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733439179)))))) (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121517887267174711324)) (.fork (leaf 139103053766869) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918371161129118) (leaf 53332690051161)))))) (.fork (.fork (.fork (.fork (leaf 53332690018385) (leaf 53332690018337)) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 63228697403427) (leaf 106993846205060452603936802))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 55531981545509) (leaf 59930430971941)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280612)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 128108474425509) (leaf 125909316706469)) (.fork (leaf 134705812644005) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 65428391780423) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)))))) (.fork (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 61030211084363)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 129207851638955)))))) (.fork (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 9372022478413690945710))) (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 141303419347153) (leaf 141303419347121)) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661))))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243)))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956283609)) (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 2056315)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (.fork (leaf 141304224768189) (leaf 141304224653501))))) (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 69827243532351))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358985951) (leaf 141304358985919)) (.fork (leaf 141304358887647) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841377) (leaf 70927023841345)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023611969) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304359002353) (leaf 141304358969585)))))) (.fork (.fork (.fork (.fork (leaf 141304224751857) (leaf 9482770506747171700928)) (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944))) (.fork (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3162383))))) (.fork (.fork (.fork (leaf 3211535) (leaf 3457297)) (.fork (leaf 3178773) (leaf 3277077))) (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3326231) (.fork (leaf 3424537) (leaf 3490073)))))) (.fork (.fork (.fork (.fork (leaf 3522841) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3359007))) (.fork (.fork (leaf 3359011) (leaf 3244331)) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359035)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3293511) (leaf 3342663)))))) (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3457357)) (.fork (leaf 3244369) (.fork (leaf 3342673) (leaf 3277139))))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3178841) (leaf 3178845)) (.fork (leaf 3342685) (.fork (leaf 3244383) (leaf 3293535)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3309923) (leaf 3391845))))) (.fork (.fork (.fork (leaf 3424613) (leaf 3359079)) (.fork (leaf 3178857) (leaf 3211625))) (.fork (.fork (leaf 3309929) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3506553) (leaf 3539321))))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (.fork (leaf 11678048302) (leaf 12483354682)))))) (.fork (.fork (.fork (.fork (leaf 14228185172) (leaf 15033491552)) (.fork (leaf 15301640199) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500))) (.fork (.fork (leaf 10604339230) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12483387450)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 85771570872336))))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 102264245534736))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 138548129792016)))))) (.fork (.fork (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 102264782405656)) (.fork (leaf 10201194520) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 92369446043676) (.fork (leaf 94568469331996) (leaf 95667980976156)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102265050841116) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 131951865233436) (.fork (leaf 136349911810076) (leaf 138548935098396))))) (.fork (.fork (.fork (leaf 139648446742556) (leaf 95668115193886)) (.fork (leaf 102265185058846) (leaf 123155906297886))) (.fork (.fork (leaf 131951999451166) (leaf 139648580960286)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 102265856147496)))))) (.fork (.fork (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856))) (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 102266124582956) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 102266258800686)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 116560715481146) (leaf 123157785346106))))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 15033172047)) (.fork (leaf 15301640271) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 17046683727)) (.fork (leaf 123159530176596) (leaf 136353669906516))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 15, 39] (by decide)),⟨(m.upC 7 1 [5, 3, 15] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 27] (by decide)),⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 30] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 30] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 41] (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.upC 49 0 [48, 33, 17] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 39] (by decide)),⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.upC 62 0 [60, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 60, 46] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 39 5 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 5 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),⟨(m.bitC 48 4 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 50 0 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 55 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46182978195466,151736094461963,81369497767948,310099059052557,327691245096974,362875617185807,433244361363472,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648984,59379265671193,59379802542106,332092513292315,340888606314524,464033908625437,340889143185438,464034445496351,393666775060512,464035519238177,94567933251618,367281180872739,376077273894948,376077810765861,499223113076774,499224186818599,23356280872,27651248169,57720213547,62015180844,62015639597,62013018158,178140481753136,230917039886385,160547220000818,195734815412275,230919187501108,178140479787061,230921334984758,230917037920311,459649822396472,477242008440889,512426380529722,442056560644155,477244156055612,459649820430397,512430675628094,477242006474815,512426378563648,24430153793,28725121090,398961164933269543421546564,58794086469,63089053766,55033827399,63089512520,63086891081,34536232497912903700555,178141555494988,204530908565581,239715280654414,204529834561615,169343313154128,239718501879889,204529832726610,459650896138323,486040249208916,459650894303317,486039175204950,521223547293783,450852653797464,521227842523225,486039173369946,521223545458779,21745864797,25503961183,29798928481,21206896739,408630210234900743977504868,32174977212080062009445,208931102888038,195736424386663,477245766996072,490440443531369,543217001664618,477245765029995,490439906529388,472846644777069,490439904563310,543216462696559,208932176760944,204533591281777,208931637792882,490441517404275,486042933760116,486042931925109,490440980271222,490440978436215,481642737930360,427975384820241810414702713,34536448719079703908474,244119770468475,230925091967100,261713567125629,525629111111806,543221297156223,512434432610432,525628574109825,543222907768962,525628572143747,244120844341380,239722258862213,244120305373318,521231601340551,521231599505544,525629647851657,525629646016650,516831405510795,552017925083276,31947657357,33021399182,31409672335,31408623760,33021464721,31947067538,31946543251,31945494676,33020809365,33020285078,33019236503,26576785560,22281818265,3664450022650534889795930886298,66311590043,67385331868,65774129309,65773605022,65772556447,67385397408,66311000225,66310475938,66309427363,67384742052,67384217765,67383169190,60941766823,60940718248,56645750953,302267762492004626020765866,274910391472299,266113224183980,266113223659693,266113222611118,274909317206191,274909316681904,274909315633329,257312835670194,257312834621619,257308539654324,547622564827317,547622564303030,547622563254455,556418657849528,556418657325241,556418656276666,538822176313531,538822175264956,538817880297661,279308438048958,266113761120447,266113760596160,279307900653761,279307900129474,560817778692291,547623101239493,547623100190918,560817240772808,560817239724233,543220758712522,543216463745227,279309511921868,274910928015565,274910927491278,274910926442703,279308974526672,279308974002385,279308972953810,270508584964307,270504289997012,560818852565205,556420268658902,556420268134615,556420267086040,560818315170009,560818314645722,560818313597147,552017925607644,552013630640349,379611858025047785011482847,18986355933254229854498149997875426,3723878398533908715133967536356,35421892403824187412711,295012731564574974149791977,25962752021863252519119547878772971,27451673835331179581678,295005647204103767823323377,3367337155829698736959615799538,33588581533914097254983533853282550,311907879299243541086212344,23909610725211147211001,2416152827,4026765565,6174249214,36780085504,38390698242,40538181892,44833149190,4026896650,7248122124,11543089422,37853958416,38390829330,41612054804,45907022102,120960507810071,129756600832280,116561923903769,116561923379482,129756063437083,129756062912796,402469848453405,411265941475614,398071264547103,398071264022816,411266478346529,402469311058210,402469310533923,411265404080420,411265403556133,391704363136410020340699430,391706724319651455163306279,391706724463766643239162152,31289353326164871090473,33650536567599693697322,33650680691583862575403,394124871286943072905269548,33945864629959086248237,191337842970926,186939257491759,472847183614256,481643276636465,468448598135090,481643813507379,472846644646196,481642737668405,222127925072182,508035851194679,516831944216888,503637265715513,516832481087802,508035312226619,516831405248828,25962752060549764190503219527389502,2525699939344351588937154498879,25962752060549764262585005237047617,2357267556681259372349974155586,101210296644,110874169669,86178107718,37635807919851809476936,379619974628471217820340554,257527913381994995692802380,2079965361398734984301899256142,111947714895,86177911121,102820909395,111947911508,110876397909,139587144321126226558567657786004550357399794487639,20203726429766389912307142815322464,295012141304800008190693729,114094936418,4209126706414113260082641113443,25070326037989090763931326180462950,3783414369405650210799482769767,461828554846805744978694505,461828554846755158853521771,473913975381508598435877228,494455678061052546466845038,115708039535,2297839181240535331792960917872,295012731600610359648588153,4100197654363700845708936089978,117296390357397353511685126152612004619517305622907,2139382855178826834701491671420,2476177510334592010144664064381,113021456766,82956423551,116243075456,301056917940763964056211842,2416744296976998214624686018948,291385511383846930658562438,20852832866560408377498278493196679,278084965896596592349352329,31288614639056880046475,291386101679666085457367437,3060342529211794655077981491598,85080896343200216257398988732896514450,2416750342639168027681126224276,102286266773,113023685014,102284235159,2436495720376259463441191375256,297423793991242605182685593,308311653576219430940381595,28042366043830084112797,229723062631056051436032414,301057360662582140735721890,102284431779,3773395991840173693419877044644,696981374102783336584288512231770890441125,110337495462,696979375635865440794415236090395668844968,478750269027835068952154537,484784271504135513069195691,102285480365,3819501137640591791,101211738545,295004909280271238586569141,301050571450086497807700406,308304126367774272855937463,2525627403204806843238224007608,162185370026511246986551563982979011001,113022505402,3783299521305122794240196153787,2466236504464184582819367489986,470287788290532664729211332,105505984965,8600633083084023788327799076557255,470277161668759962972721608,67797605706495997883648211980384342476,301055294375075096216506831,3119739471842978618173023195602,2139382857244862184151906390483,102283776468,2416744297419774144189433156058,1881890119114936044387171766747,83086648552810605844948581005076337117,27009186215327559356894,302266581756288517379789279,3723877189608053071708579172833,70456386216624327301416111297609929186,3763492480381354750471275680232,10304702164991478401066422056653291,111948763628,302259497323744320362975725,301056475002715806500065775,10304702166201142054406405964435955,3050424501049752422387882791412,37192671763905632932342,111950074359,102284038648,3773381483992414502928971338233,25475964356764217491936660864537083,37634727005355653272060,112487010813,284125610047548079492993535]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1771694045054831091999551617943403835845620034012946881730807953122211765693302829963078102179902438399322994389184233095531196849694282526098918140533545693916023794858925025672881973589521453489230651148533494287574026433623017632430585637984143841863738149061979731680134210260750694469715277119184424350429856878307554743071439877164863633320194917370202404224318916419211183349338796231937834547002590701096428466960083333142545946366411520445642938698088653794563081776344293699265134749617737376850584155341154552135778220465340706111262751981645539664081336839072180291540231680326503554153256945963679350585052051007733463293877714127719701745530696082047736219260268772851568607320755929380009103227934447112078942152405749400529495528060826416525587640084315960090131727324532084522042458680570128837468341229535145829753941216243675158652129638634021872424145232525228244895033724301728593002380322511975449935236119073929930446452113066891445355176397617887889845690016089439299248780121387796151038028690843973716330956163126446449424613883430411367152851816756172574987084558915590589969562441823297651519650218594034664895471772189750630428816752384481194521048018348878835599717433011472094528516410004329429367124452765813456184168119875098260963773352953312922891543367727391813826582527919139427249168203685358286332577921379475269583039375845681002278909398798582209486653230328687451527937134825871932774235555907846380592377941883162961299337305954211591803461192332999617129402896855661070258554029872989078187738868682803575789520244947923272761653691503045183100579380447056412246814471856353135855402574811702206284628927969575409535994839048647394184375452007110028339644918682686190281016373987593821464434577358030669499180429472081902013317928919037706014930280587917542617474645005064590266183268562160216047796869611183041730992466565680524500569380042255142151353419317935003687700005173946162491558371438323410659426936042157966795274218770360480667210125354304493386281942084086935071634818082518759344656690488851249456568050365269427095591236245446368491572332210742918950363780250273501740504827713637709002673500216318872391008460926452383318172499367571564890797871588269695930823807674248537092186823260574830290535256445310336733192063522150563988356649582333520045825797182139239475444571463834245881520100784204439770416458062425993310498686924860043951950756995633357085230823464980042855317978854407841516984877788557235201143743842454458269552633823940662282598440037034139366607099786001627555786114680043066508480258567501004241233783152932894076212859406673420134655310429790485146011664614136160575011214966361262360807515409945083778641295991936781997216821298112361529963728810333111648117406214169380904651564428510813402974420797247865630097535680804404535957154962331881923782321481336798258327369575244558920804896693848827760100376903301863410277383702688944387930544035075910948630366600557750138363352382145132930440920588599968282185446000180307494412723898601716732363336759648027867973796889273695024285576666532895012364247846703399226679549559742717086300382272160562034791134493075389664673475670882305340820040841478190595757016404181074661271340692805457624335904547868739224334490066188789875564619648410932069918899984524482182699951264207642446986530895400316654520942516716624797734769561526655086525238927417382978321993509533146947085306717444853572047954669761190271609233441372552211588643732721681383614837198604132496040320726568339697485530662578971324281036056073799441266954079358394308178241581424352011173029700208876598213287214285999672097908435527323951217576521158755188060635611737592122699555609869676256332498354914203545200760236767438064913910664817540210801623334674158999022728011834485212090475685739461633722677569429098583455938824204641053227059516180285961219723805584664197503053416332396795571313567908723863613835595128514278263832467995982475777701222273150340121363174911963413099957993891327874181777484451658030040109916150765637853368313551536847069600247558637506351870508846708963712584624992083331802176829864285067160069960889996891077354227222342891996307585576636301245546751272130620177620806964668021819544833312678550052802799452689610752316087989465070557120629086937688328498876756375052738164913389159706758467307198837449138470038518240380930)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [295012731672674566863458816,3723878399419406515654096589313,2357267556681259363553881133570,101211345411,308304126367774272855413252,2218609807291405805607284118027,2218609806404935159401411449356,2079960525695456527984223687181,15416443855789556075619715643904529,696982703330274003277621201394617241899538,302259054529800367040696851,34536232493505190302229,297430878405763610013012502,2466237713242430244858865783320,2357267557714277038278685790747,3169281252668854067275066937884,24339961177118580650671964993720861,2436495720376259463441191571998,2466273982050450724810612576799,36749283289814641971746,302259202175839138057359908,308303240906033336071000613,37634654943360616010279,295011697718145550341771816,696981374102783336584288512231770889916970,26043228021892487421968038046601777,2495908376090808459675139052084,3763492480381408740881655829045,302266581756288516842918454,304684728327017044555895352,37488324078818037895741,37193104116044647141956,3733781915305984538622387294789,33650104160455031427658,2357267558304590876233798455883,308312391481982579375968844,301058836456188620449813070,24989077542822864908519858592584271,70456386216624323759461067773664432723,372358007887384040822149717,115170382422,2436495720376259463445487063639,297423351269384840449135193,461828554846790351815905883,59818018515166774244110451217749119583,3783298311641415349487571767904,1938453072505124126963317885601132298506850,4129908215306549972306515071589,479948568225676996370371175,30506011848043778176238361639555693,297423793991242607867564655,101210690160,479958604479581744309408370,70457359891139638563532955323616924277,110873776758,696975387951878086046353748768250269405815,115168023160,116242682492,3773381483992360453135567295101,308312981777792938081489536,302259497341767518455140993,455783925748717205942375043,37635771961429442105990,2436488466673677722497690833543,3723877189608053071699988222604,3723878398533908688737902826128,116242879121,3763492480676610742045980365459,115169989268,3773381488715303467134850044566,2416744296976998106867177788059,85080734083956028483959120700346536605,3060318349957280364977865233054,25962752021863695313052498836361887,301050571432061101766021792,25962752060549764298615999131325089,25962752060549764298616000473764515,2436488466673677724694029636260,253892933046530587658666959617190630053,3783299521305122734857977959078,696982703330828645146361929322973008728747,696979375635865440794415236090395400508077,36749283285420354081458,3109780340941191465814249509557,3763492480381300654491941311159,25962752096817538850997489246409401,111947453114,3179184782133911252293593731773,36749337333016075899584,257527470516024240295744194,3050424501787622185336264856259,2476177510334501825987165655748,305885979562621034839184070,114094019271,113020539592,86176993993,110873252554,253900692985116129179112142,305885979634683029876970193,571742174032912832430850755511723606807250,241814238730091270764696275,305892030166741407243735765,461828554846790343225610966,30506011840789780320504639868670679,372366714822651027402134233,2466199027616526871086307971803,116241765084,295005647150034184015811293,5397335743342004957008384139956039195459457758,36749283289818937463521,305895129976429694563029734,163514598081719703039442565708676731625,305893801864919384413311723,3819512132756869868,34831632655246777520878,3050424501049698372594478256881,111949288178,3624823851101936661010415194867,297428516934256594264888053,285340734711801393967174391,3773395991840173693419876520696,696981374102783355927101626065837685215993,83086648750900355681845256572353123067,301057360662648111433388799,696981372074324490308988527741520248083205,489630011036498777707057929,9317956058027188911068416241286539404453251273538647954193,32470161148251430589203,84415795448678549124518348053125010198,454574999821002989960434456,379620269776376397172642585,3783299521304906568672933286684,85080896283817780883480220993607144221,3763492480381354750475570647838,2436495720376259463439580762911,23909826915584906826529,35420667275173707649829,36601258895891119215399,20284846164662158320711406885868330,23909718829193849738028,166172485690399667443894345174160053039,696981373615926245292694270235690526577456,383168100815253521239532163320635263188547134939370292,33059484033738884518710,288967363785980987213878072,3773371812585659403318149387065,4540129834176254779,23909772878986988360508,32321614270791040504638,37191986873674107360064,256314707179050564649096001,696970071039894946381681397786508253991746,270822406301289403860783939,2436488466673677744489534001988,37191554706249824998214,34240472037204135482184,3793203037191682791817545257803,3773395996563116707419159270220,3763492480676610709047746138957,32026394321216353145679,37486702611429177889617,436437274973455094019986258,470287197922664710911759188,459410703171527897864082262,33060384698677232178010,2466254643221347166923028042589,2515764992124405309390612992863,2515783127635229215281160000352,308312538371242875119604577,278084522940441686430323554,2218658173032152608243228480355,2387030109256473946003744887652,2466258271770738283597288837989,2515764992124405432535915303782,2218641246004390461198912328551,2278072040624018564600384328552,2387030107042054009225672004459,391706724409732243803738988,2466254643222373994235138282350,3763492480381408751883483222896,30108185147923100734322,32173968282603196322675,32174472685761461818228,34535655966782998516597,33945143970446965805942,34535439789602838221687,34535655962384952005496,29517817271173190390649,31583672463447323906938,29517529023204852634491,30107896891158669955964,36750039967126250623869,36750112020318482076542,406215605132538870822867839,360275538129065881879253888,340930363327552033328272257,360275538129070279925764994,442483380261475680100225923,336094070185619924984599428,336094070185633119124132741,319167042423477278177629062,319167042423459685991584647,423142632894712303955415944,423138205676134613663028105,20203726411630140552030784188191627,285340291935918021595534220,253902021312832249476518797,2317670402008572980256427611022,372364058473490014717514639,379621450313938522672108432,297422908529495076428682129,308303240906033340366492562,279289906697023172663088019,19554540751508868847430991642235807,1257898213499540007081870234528,1257898213499503969488221246369,3763491271455336935668464653218,3723878398533908715125376586659,1257893369531489613829794567076,3109856503562975099229216084901,2476177509596668168808595821478,8600633083084024328786146398639015,35049271596843900279592537636475816,84415795567524424396280674722102875049,696981374102595161235098419262847787504554,493256788495342665231176619,493257378863210619048629164,483583611051007752809288621,488421675800973269150012334,4090272371908672979719595070384,4090296559280619463344416560050,4090301396164705704361229620148,4209126711137056274081923863478,113023030199,104430277560,475112864947218479671546810,475123491568991181428036540,108727866301,489619974782594029768020927,109799248832,109798790081,282920816586768161509872578,282920816586768159362388931,282920816586768155604292548,282920816586783554941096901,282920816586768157751776198,282920816586768158288647111,282920816586801147127141320,2317687329479129040465861415881,2515777080644479486748745667530,2317687329478804754899579442123,2317687329479345213251196425164,2317694585100622496465085666253,2495970040015913402349822809038,2317687329479093011668305581007,2317687329478804772491765748688,34536232493501968683985,30255578934535570723794,34682797512225863111635,4863988756925354966,25680714368654209061849,23319495072034088424412,25680678313468911031263,32470161148247404024801,20284796639806441709928708836299749,1198451700629332496592531133417,4169536812676645655879899419626,3179184781248341367782288167916,2416677798529620899475105158126,19797969280834683930549271726265328,18661797760679285456988463264830449,769333375979535178926743936834309262988685059505918974,290167876593017188353741823]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1345696729549568884634764244134323201798731594293555257353920471393015381629331894386580776089319484460473873558248288808985033426297925349924059321699742956043231118757907416912149838758804390045462544729605922754334444749546870169001513119175695089577281905493743875067256101784268106725236863125288787657047903871472287006563867965162435441695394671060454717176379421599422460057660041005736720612373832494937500934752326875418387701028018612368232664381739510599224043064358039689370089742143101688136767854927089345080260449992100290372911988976913987468335440728367604593038180589964368658604671268518533298060960655945098029802611553264216545213857824895638510655127334661808036596436644643829269292016131074896808133076005881454063479660479179413137282875279532153742128762580520678497720412085691889139434039649943556560542623116329018390836671054175455376860815557385981089606208249521601025309207390718603938598521006665499190738883313493072386819859000787693899157468528953363760817462989627505148795541365917409774994191426690335550292027169004467697727145195290775750069434847497595491584664710520589850264644216550965751082460282806706239297507411370222316860564098857405231315193486121983407423888266480867803017253446824983025040640156531431374279805872454207855790541920213061919625326079488894251547541567947863308285604266822678506323622067608347709012563771253954511063021560047586448231986210894044000285833636004470109042629260348620951447159033698810069853146081209537473671746560180381939339780717359962989066842910819832354878375699033053712619972825231917572224683891374600734701449439833380323993176710646180274120441344334563928525607873712895193103674025417329319264525686183365907417468205309493634873215936729183118403449389057607822805674771759721601610238978521388500618133748781352534065281758218016491901106941507878203126793302191774727704736474682782084258357693517914864521675754000604562740934042720265871413733196690157862480513947838840534773886436005567214772495892310014671537483462952758253532382826748431514899766188332329075920964049848140448579250817630580558811881595631380235613747439163379662115281647040976637000660274844664362168808711716324943977537753728172069258209391720675479220621759454802181969405169893583872420338720375258952672937511882331152611688416331845783212868989057910240354948103101357091180095823174133746200154530780247855778132705483817421020898820177507919851246351034089162945337581736215406173435522485362314049600202356907769417413094131143131296333819887599026816057003661295415741681450334650366068853127935763719115562207472598515570688787907380515875965560100794178835914487422218446816123628347719223457318628836823197736362172202072998440398058800516417991668171367386923932333644098798618012039164891712847131175537960116849087604994909860306078241196561845953426575374185271426175486860381710537324897372947911546065404175932781641084076747080080684215223582406250330954857383772610092133864093225519181088759160912235233709368871434435230523816190014277898743695994991230849597863979043540292782074057093083956839167882337671071852450001244963282394890482911824834666987559600990765528144499458339861144843833071663622027678866440730853983480820121145676371468296438149772268830729174755337638168653962765971847632764779177707274077878637574600901472089193883604177143522926287988509998737886951614752142067083608239586416231197379287482254872371473931679400486736784200820003529674397357203093104274391964961543691473771389777630758971638806573972173089298910201854003375852783223613941544203466724916762157965558385844267150951264918064245495531202538756602899357369358987742007912782036003121173924301610488129887877075564366090307937362547690506250124941080543465730730728499566805544661303806534107249848538753745022384662836040178522432027878462250068440584384892518163809287109938476407254980706950634401678066343209643886052489404011251234265935068101323193994234297744649484411026741188890150)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1723408403692193909041206793231,24795342688717003559961,20852704107499319129676703869441050,305893801810869576514278427,291385954105665107338073116,696978715322273219141696915264996085732401,422945898585938157021646920298802583840577331518680577674755052714,285340734711818994744169704,308303093296032159240262893,232516193509913507514523464564883624294145882354920443281075347029677755471202,15603942085788440124849627034671193133421187038646395197887084653428477238497468355964,30506962616218127946426125511300482,2476148492572930182314990343572,2436534410725430145565474788765,3819512132756706729,127827493566778901502727699809703990222570053021463952867497711478604354408158771853268442,25962752096817538851023880478266843,91354736381896747768182624607240354552355786462687,232516856279796959829922789284241032463133760436329524283520748821538023544297,2525695107773648276458404779498,6253324199153043715372595002687878550383849888271871907308,93181881081063554290827703815467796540782906578414,51227280885304987289743623409103221665410204139799003626608114,763345239154424281661693725914047674607403550005663224,1889953080166737908397162386977998824811417326294491508087641186216894939186206207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 23066291044258918343161795353621514263443697041192597185113240584915903772924297162236809599164652269617810313784766008959187525043128938528733367475267085315551145739575699568152705771891687086407933921269025186088841086335003922133077105097875914466555129312104361351726551440561131866900850029155487716489345980980954818210791964861048270768114055979671735958948054461517394156002790219480157103890839276951455096276466180338956309547876742995968782695252759262228793932719631194459898550869546974682069745772062252732724715487667319773977272332029603240409726138016007447198599158940923559858620791579349019254721802779921841222135461378282864037426073540721819067528584636525294349468571572253906968682845164675744554231731596869539075376778741697052481891488761021181752484250668348462838564007029303784080459533400968218054038369100094639955625966535361359330699010807490328335008573477614420246886658850342362979708945318311620437982433991899729971343375968341865035535360591899756477120090027055418892794050437512482312658479321903073057869650004924480645934324302607070289486109647872251198854256762344427989539131556236179851665274527953562210698626661343086887061715584911119948717444239658165764440131161218625248392142683244020675233066182412781701486332598623076914724699514469555159949278858411504345802306517468497653940178110642259717993485260025543138303444770424414746621959121880977230462107772066033775834075634161962147132624936461546285881108845343829112222596323928967033259317574553635148790368923386718531506488526888788738970626676825126691660679819308937119756912851854233202089449949472353123360775163539379948602547267395898634551836894511631559005648790099762268460902887580543488313033347780565345775567984685345089222298074664977992330999053835208827334955827328736234120933591534780491717028999579839949230313111744802425966266567820669839282474034211013263235761597549784882423945156587135049039612497829361710576818178428942251708208339486477218724349545242495729256144021674882600458219680960951257232640939626368644265370551161756498489568225436320430718288943567284721921771839246946759430699271600534754217273064927428168767519234859400840559275554100636149811074062531168925427365914698747357476481874705685325041752713326862555202238066147552120475954307948614873181416407137851021330379851490478137592109520516227146509247498169800954284447132622070341106411583750257022017581117387258453273952172272207339920634881425575247009262002821426863309720647226457970831023212861537782953641382065359382173207105689009677514182505414206099013554221521480891254442362178285997611577765631926957222178458426829235346658730053765216051897872849971315349585379652577133579076694276465297404714345496848211360984353534936531676370926208794007578799563365760091617223658064507086621293759324766287019689163331585805827015774453335607302362098448707442470246316221931287639658232372245158847803862201944074)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416739461273719756116578145796,4576066273292424756,2476144861072528324441068770870,1312287004127529658985087727291440072627768,34240472021809630516794,2317670402008627025684533745227,20447046011897116604632826269275727,308312981777792936201655888,34240327906621554660946,30831778316589461103425851427264184,25680461966938727683770,162185370066125326029101556459362981595,2525699944067294602927847085790,2387034944959824462117971302112,249913038346299138246847887147439757037,167502525477800362327216208234809530113,3464761279671095423616818555666262273403195743658551170861767299307330,302267467019820483630143300,302267467019816075650635590,2416739461273719753907621893961,27156778182317086840651,268409573888093161519683405,154209028139565681923057529752102639441,4288330689821401220373610633042,156867889997223168094090569998993856384,2476164203885642158507327035265,85508060684971997850625638176406185527993214834569,155536227646769579642156153874609477514,1703601363063627824642283935628,28383324403065613710268977608018047769631646932143188139063014497719293916,11463933424691463036635190658859422002907617249,1388516236492808304883015699537800056412132,308312391481982578569746405,51628966332553663471311102545071231025807383148900463303071725,310731423892980938812856302,232516966694258535145515187914925338859250821499911729086906945708128113399791,1792753599992472038550908311537,422945295861607854593050162969875225723935618977534688321258526719]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1335446651044917969040167931470709255444267556117807446727421767533156757239354792114536082048041754232620001138311493737989921652872147856141056091657743183503109793844955420883343911593996121131886374819602772168484555410723566436119493974143483146509878280567512902698833512443780780463049392033428637470664684143486251771170728085974108573676495089634045719910872566968358372202148449043710279206132823638370724757929893108793556875238643876438194504008579869987358590311850711794840184979287910225495362148872245566676083453232497596148899706776040873626338411206619707093536434189347127580868617825619973442486168832457665053532598377567523561319973289994404697241559547315869699165319194446564210658225365142254371483820519090365206496417515348823267253687820056349266457789562866196351700263599333464745180221208400244434028471008514496962577426625498836655769248745711090357175559262594429609935797858042909021821721708967306893959045076161165157230974693271327582233580481306618343206315827228559614148307044322529047576338682983908453758284995313888674600410147765445095224047790656285502802095862452719689022593600816287222571999930142995594414644189131447283312930099645336920671063301634119891840298369236221191349547940775554777974236728976954788964810354491624240999835467731029209068370042356716948112904439596839862587491087594751765069803994401287802069985744451355392259333864426153049877737732626930741181904568755232016723879271769440754822692267014004949742108715026816553710950229214829455402511996990576716651762906791378573312310032172183393491130907205222521469240755747968794023170716014262179425049226665702290462571628123187633830410280830123849233265990366132157324581999382292272643829780321810596022766713141717587322613707439271751272369029636164815054209057061383624172559614485675145538068779578872038057715703013986825906220073733505032665181958470812510636774199849640991760799495052861271564609007449756357390144068879493503338921761274716303801839420936451555508716320443163230092365005296468454004577936196960965193162263139646395607338519956970167487908797460713323574830541538948620865061774705185689790719029765541835244070028637311859277565466777230688813102140415685711234274351348788648373103648794345811768084437902094491888685266499530163973053810506252055409826719487339351473911068088618480405516404632938313928356278553136738643811871965706586200551646427233983765530263433774946859352658930347966715672212334284992381192935302699644493684947306059754791286277630122689211892748576975644500042924921092676806590316859034770946233982613460291837439992944909829847355914299343674783150368906833971117532822354884016460839039571773715125615987877825328902112698720585754732658323797929292886284155254168469607129239715015839084730460618464653494533574089430611309001833251657358930729789618438921349349493829841409454420776573497451815046468990126277918048690246410029437718651224875496189345888677038029854603525345582981623612841205127845036942400388020388250752)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2436525944407211570107343935523,291386249379750242970802212,264782796933714012697237542,308303831273901288814614567,34978161647371867461673,2416739461273719729718365952042,167503012097160015910174668602534074411,295012731564508993519982643,2436488466673677744489534298166,411048357058066173695498322,290175256011325970941253716,166173297343346817027320409715485775973,696981374102783355927101626065837685741795,308312391481967185406957796,6302334118695569880105729503672540118806348705433406806245,297428516934256593191147751,277153449070441320806481346283101100267,2337483489923144791385045080300,253227345304788505297110627480798632175,30845766654107052022000,508966625503837137563949297,10385851615280202687426567234558197,3763492480381300674281539541240,24989077562165678022353925388540153,10385831797359241744817104956594427,680636517184281176642360187802761217317117,2218658173474874466012257720575,36601637270827585771777,163513705180270131314024230653755332866,17769470778161000238398614088030468,3921925832277013384419533461766,32173968282603196487943,34535493832798366832904,36306615475246240864522,82955770123,275660472618516384740186381,299847992103104139846981902,32616654085183168977167,3109858921414632362678089488657,37191734672094974875923,304672329250560599309293844,26043881727984345999176293940336922,317309547632615659758158690172641915485339541842368799,2832520458062155433599218325793,26043881727981984815934859117730087,22392978635996709780170508754622762,1125473186273193690495435806302118689965776031868655918,117291216067217618419757989511375169434893341104450,2307797108824511213115429230916,4107742508908419397,2436553755900015493231129434438,2297837972314715717163786213703,2218658173031143797527308802376,154205295978110067628972771087208683850,166172485690398457189837095243128576332,696982703249649489134168797521465664575823,37045314008291889781073,2238421686427551918456736684370,295012731672674566862412115,83086567492464192736482687775843293525,2337507670653596706381431478615,85080409585200949090504828480282990944,265995560126495510560414049,1388516896887678726222996641882120607734117,1312271051200812572689651131611051885205862,1350403942564537833399225782042702287706471,2159163297520647770226830481771,144902403591351316127886677234905127276,15172846946064592977805315045988719,27452052210267646138737,1350403944430539332438731522341208832809332,36455018197933184129398,1285060426603059688524797302272658282256760,27451889966313866500474,2436495720228595419067758451068,277154422952952319775224271699652516225,27009258248725089687939,2436525944407193544710496950660,1344952781555551184056441846957677208279434,1339506269842891821955375832548627236919691,35126023839124121131406,18661936393038280880805719147682191,2357267556533577324573147830672,25962752021863400093072131648690577,24989077512599129068293971209984406,1372184672503439754331684607323863545420185,20447154954256206821151155791468956,286547741313379242513242532,11240887867063642683024572968393409881541843366,34978918342278345529768,696979375635865440794415236090394057906602,1372184672503469469728330842999769879419307,25962752060549764262578405214034349,10225193418219527299371861103900852836386578946086748232136,28042438110221288937930,3549179592655149516,4120019211105230403093096339917,680641837260320210849177688211651086850512,1361287663909043520254777381361671472126418,1361289658887129437629985866436475190385110,2218658172440847987169676892631,1285060426603059688532028570113119282403800,295009779833293012843764185,337305357765055501694081498,37192905966481298561500,2218641245414040607644678232541,696981374102783355926363648201103472466398,85080734113695610434880810926968805856,2416720116099134423836301367777,85080734113695610434880810926969330148,5709671415983439944463956223211635852524001765,259947093583189105867266535,2297859734160186512993977932264,1361285005047542411262503788263600477313513,3050424501049752422387882269162,256315296249730074923407851,290175846667452899757824493,19311171596153290128352630305921520,2270449032992933821782380903406934020233721,297427631472515661773642234,10348711021246370510237513185334371796296538621,291386101481408735602809343]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2241651493446307602591440177046456654626786041978616690064683879792897361427938901709732115810499690519380333043390429390588310301708573502194888314667729479233530115099208589691080374650846674404431836550291508278631547578717296266186068807560103273868701873897166819602166211387111420424922181165038239016553213949287209365936549806044780052427433653271723503615585723203842856909996536393644831192741196556525008313255184953991677271637616626354029056509071417204525622977344774231602162264654354653759046840825147278997354856898121019953358399057043387752051761055154853854276375570786305474330973445543068209577971689638230992905166119259388360953880966301393609870860697652913251540696846088081410636424819807930054220099127854331239974832857047716392248648810697100058905767833073476232091471552798775624020014268751264412710181603879731950825490873318204755241374235535159942818179827091251606098248735853301595904035181840875355228611887277808256184879623851428890194551267129444394961891540927005868901879993377196269716138025801383007895875096190065978674832664660828223214028992579405112694171498328464070040422500221383834915399309698099384135724512193067597240030375862578490004223058366605631432172850137746309604882174640609789211104186003427452348598157533500794040286376373720852707210957170905780842879856551130246564610935088594424795325615573545149194435805376471073062410058802205910276330709701567568713030528777394362557069674270212148836180214005878488053261010893194341862365612894624289675440282172236422742791794966098676228368998059434885909175135740223849792169077066014350666422054653327841577598580716547888055332462864184529635516050854968556796488444129584662852794615001598179443646773503475936779380818604075242050308298161982721764805678626117847188255033032973459683892254316623194044096765035730395780471443164251344853453968209494095868474526835422531376152584155090833093810533724519826516746400892142973276941032975663356767163741257524705352061639227369695364749426842618428224985908514636452615486185577338747771081855345177551984410518995499554933438742755573260107884820105582885886740159610135385336969538409437745505495056412226992356902667638232097309803449880951471927713667057797159037263641422142748109354901900943063843029997610139149142764735504110590226547114306960401065685860204307987900322565249641327357368614357747806555849448394551809634353679282358337036362400885646599986351871560304531561980672906149551762702425825032736084516349774583711294877856873346820312928840654228164165849422526443170658504556190194093557838912265818651429694154437527414038175963517167217563391456089464917681871139961997164543834865620503621192152813151254482993661761504489996528201736159882604079428113057180700333880784473622350237431300221420504040361616289398934699920135387224611526699758800504444492634533651062442083887982275096092388272328078785042750449973133282235130973263522684828061032117950056893435641078930884006946690293326692888360969221229625168432899784986422465554674318231209108899891153511265833792205339337595273580415091068427824345008688689521321383018646348251783672292416659910060225380888659008586672823670041459744131726607491088425350072697786256232871808203768846691270189376818965898591147953275203815514747555481180059072778388642826243952764217294508143469798370729918)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [301058541308287839143500289,1361292982525234388692270779564035243088388,691536856231969060364920366684918390987271,301050571432054504695732745,36602375944750834129419,20852842772501821809555395412171276,188614860848215382859586061,2436487257009826217531498338831,4143813095423580688,273244834714925284021344785,3050424501049698372593137064467,301057360770741099560049172,2218658173032098565047700036117,4050661917871631396599383661079,3050424501049698372587767831064,18243686561005654557808087485114705637470837277,1065681701128784267321395332142932783121537472054204964,3423140386208717351,37193104124837518547497,2466267943767591010989392140848,17525824341162468728607610947967539,20203587747832137356028714482014772,31288920883831541242422,20365421138231644363140675460995640,493260478438632557954406970,34241282748907394603580,696982703330798934589699265315005591984701,3763492480676610709049088318014,3723877189608053051911195859520,2227012519653604516969650643044061765900865,34535439789602838321730,295009779797257610433043012,85080895838114635599865756829499791942,270822407868612443466766919,374183153098463745821511475211967241250153042697919053,301058836456188616423283278,2387036148129485328603557599823,3050435381382074904257051630160,36749337333015270103633,9991871888774186026587190152409919940752972370,2466267935355065087440246282836,28558900518836120726619945607928406,25962752060549764298615998326020696,2456268905473147156973986945625,3423138174298004058,1604558906218305766707298179676,23909790886787887798877,2387032521352044518912463149801,2387032521352242679496432884458,4288379048182855850182652730255,297423351251352848142474140,64481527938966921497869624522338571712732813491945415402265559,2505873560773170629250093292504,17039446328262478808116511819330506884757199833,2476167837747515529981718928347,4120019202840080170391631829980,3050406367162404153156858977245,1355848464654430051045276923774328571304927,1339509593156626763700139307633494694173664,93912765595278599253196411536111734346122833828835,3050387024349290319090063023076,203121970107112593835695077,37635789863667294772201,262368634679266714182949866,36306507388855183973356,2476167837747515523384649161709,301058097577487400984386543,297428369414349415783275505,2436557382677474330519436205042,28558890586300848794977315641629683,297423794045288006176938996,2476149696628070683185024572406,90989450219105611911955673713072987597797136931833,1355839822237974010479724482400578247203835,34979170576848733150204,166173459780896683008791194393155673085,2476144861367676229619079420926,210376411585426209400888319]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16310180563820761918241725780299883016616223896560021549781497199986935987970622882130338375108034498843186830890195111116986750488335547798862063638221333285349162798749738918610466960736047078970758504987657134699196952147294831085365616934448517098226036078107072744677618808049864502782874156030287925050248864420940061133495602519051991450098163209593186478145136140529551224084042638795664741565762124978053687606135595076573924088278742139890228065174061856954801392610381381751648977611652227256435673803248474163585410658668128038195034101075227407885611760596050642488491002702715977232944501080551519405489030812847637859800874816103940440414414815373251676404968686931214372172109101933173570700833549909160899443011827961239318386540383571049812705046113130268493674382741025435156714362403919701319493233023715531850149946834350867126550235897562184358184697758116835968628446730944114066351382953260278180655794162702197425217675781387275045564958727065908296192726274479893805029474879880688890352380845748329249420222034924635487540055337869717707887831580083172543830041002214421563553419632049853530133974188366294046140109725130266425258985731324502136999362369613731476415677109317444355847640267756322146523971352418964781138596592005112023860085303365778140503124518037917570230617466372913112799044424671068066108674510931460991840225429703174275317980134340228265791378314060491919960744864992650011095639191591639005245522812632081185746898216279647578103337013536599388036457995822260545619031519725975865432078030907029968908362643723878446795974713143400128006179396723857635521935262386560747620899752466824459843890011667111827232400832129891281699401463546710847172387033947601792079649806672182219581541687710411848318515651892947275020341481014765672726455798371658633148718785649280087008191962174998250835124584350070965529584726824344149377844517580587207252650686667225948452015780676373572369027709282914383855452201833680491347239026744457134282295092017792855075759613172627975546201071516821996214250843723581773647313289890775091114585876017887805310409506659813501754774412363910820625482658537685074605355994760887747916213352487198913130253252033927631044001133291861742341030725011181641733028881768948161446060120721224140284316872075243242826180618609071429993572824450282561112030382847085476763211012649870929930792672768304485440637105685004135766941568004368542731137426910161365971257855905609764499306686577797200045550515006174140465834068508536511101305280474857308370477217232683279890447441303684584469242237920066236533386470669422168609330139298686066597903211531450603871045955563502297365302887230777261937205255938744744359162841559972816712034445196920815354774548301498079509629006161064516164055080091905385478604377283646441054688632847447849727648239808996432032787917741922452148754467909599623411073824429227991135883434440632656170887714175823148404742761168584923998777004521675456153650105167816165151373761820626244943161659410622031969504916479158915715422470297803593905324189334769673788107495162858402598423114254807720063913080343629750)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2466258269556318346819215956994,165508034337998357992674528516778105863,302267762492004611255802888,301057360662648111432375305,256318840042486368486104081,85080490189924980418096507144166087698,34535601934582855080980,2387036154918913922263687666715,74445774203715786664649797383481400349,3723878398533872664338930375712,20609315192253432851066100273519652,459410703171492704633396262,2505882025615091047742397357096,3179184781248305345582339824685,2387025270895963620950886194233,2476109802076023411421133741114,270822407382285270320553019,270830672082147016885279804,81849667454010906777416687803055242044370350971968,226094661642538874787732546,90989450219101622767189100175044505970136272739397,36601078573765005843527,243021246520722781740604489,24339961177119318538453712347700298,20284826335851861729320266833140811,85080734083975374691255843334925360233,1350399949444092111796741794921110823541907,27585225980556892053241351174397076,32616690140372225662102,5709682301696517132684382637595283649372757148,37192960029470452227230,11062509097488693951017125307846814380531063970,33945143977044304174243,304682365846738904432778405,34535439789602838387878,3060255481682175350000681491623,37488324131594596031661,3297028587833334958,4594082886394813615,29518339688731844582576,37635645810052944600241,2525689065948707416133776317619,2387032527107626828289685724342,1604558904890050121407663054007,47815762257045511871672,37634745028553745964217,19960278086147424687326398017051834,442483380261466868974722235,459410703171512495842434236,308308554216915279507201213,264782501767774642820324542,297430878387744801109089471,291385954105702490733386946,459410555597559907776634051,459410703171527889005485254,259946208121428378947198153,279289021235282238562311370,308311652477198167364377805,264782796915679820830973134,1267801730861713414372449492175,2486073775323033812326495165648,164178806342230367819259210992565755089,2169124850849731419436969729234,1355839822237934381876157253624306632367315,132938216022349793812399602693749742806,4090276000014495575089557380311,2990941722028486155076035452121,1267792054142494204109090364636,10304553583165017636569135665093853,33831970449157917228006705197620446,1312287004208619690570958978635682527714527,33832327020622881016240913838644448,10385792185693475230774514389130465,1263270388335738587675477683756637178698978,10385831800987052239343518724791523,19960169089388443691848181800869092,84415876746671973370733302711711669477,83086161774936595842370646887915396326,166172810535768285987940306368754326759,169496691514600756586147933799960255720,84416120006802767036113277992681086185,277154422972770233947747054236986678506,11107110617132178985172921621992952200954780907,490041835666744533217854950847330830720237,85080409288071160260177547784528469230,83085512351595613066579389929799949551,305892915610443749014707447,1842276036823921285408309910780,3179183572322485750752964517117,691534197289090749127813928426111381806335,37045548195469024042241,6866412216730419910959883594036433905282833476157209451781,276871612173775768615230727,696982703573979861394791368157268372233486,11107099728096437515142092564748812680227069202,305886274782577213576650004,2436534410725430145565474987285,117296390357397353511685133406609644165061383101718,15172975706336231232647801678470425,1881890118967272017599482240282,155537363610271070067945943285973785884,696982703574088819461061451322748981091615,2268180609716298261414101785888,280504588657422124186737953,139587679539010991618061380283449617961382667722018,25962752021863695295038106232692003,379621450422038109479050535,290167877169581299045276968,274453169950472785764130091,691534197289219505776512079511221784288556,1822460533715320677875035839789,1851340786573205404646491160354512563903793,307102431437614166920011060,1328615239042711351136616988286623524199735,2525695107773648283055474548024,308311653576219420471172410,1399410589795486789484453142734697555500349,1842265156787323341012868406590,285340734711847580704873791,276871169560024181851692354,165508034357877941549259241934612733251,160191284663678515975019082395018632517,25962752096817538851017276697386312,3050424501787622185336264334666,2218597719509165467968665034060,299838396859524362634796365,33059411971728812842322,37488252021223999970647,210377887631196877067918681,28558900518836120726630953609338202,22433835080338885352796,37486918810581583502687,163512407106055497606972960848680131936,308312981777786339131891041,291385954105731089848114532,310730685590652502401883494,10526975420052253046024065542776621261952785769,165507790493521178977739732640456383850,297422760703314519340653932,85078462147038648756967722251363065199,165508845664166816708965192033545100657,2297839181240535336186712071538,1355845140529606680952472286009100484779381,279289021235262444668558711,10385792160306033018858505090243962,299847992103141523242327419,2981114375553048459934852586876,85080734143383198392956350007671037309,3842681952546502449131768651134,1388518230497150359338124037827282993126783,305893801648711407458753922,2525699947904559663630645042563,85080896392756504340539633194451148176,85080895838114635599865763428180499858,4278471909355921905637561998740,28558900526089675518206931089726870,20690444828251811459250087950949783,1377623208685944369151736880240795543543198,305892768649057669907094944,461828554846766162560097698,301050571432061099081244067,301049538324314381729176997,3723878398533872686337485446567,2188925848915108681549890493864,3109815400085126236027799543209,3783299521305122741461758975403,2436534410725430145571917634988,295010370147117773816503726,37339579100177643249071,9219960152857744753955485298904333518863144319699136945584,28883300214535330769677722660806065,2198841455831238706829390716339,2218579583702166693220635778484,379627944792857958579609013,305893063778948459345583542,849412585440368900802466848523251121003959,3892272080959114297225393610168,3852657999701982128428621635001,3971500243473378634818937560506,4011114324730510803615709535675,4040824896299801541337764732348,3921982652528405034947448806845,3852658010328423739553097850302,3892272091585555908349869825471,4050728405987642972412481510848,3931886162216246466022165585345,32128881893141095034789059252592066,117292464925288271272839993879268486031638643547587,10225277227665946044080553315873211386386178031136381541828,18243686587591431418082624043614464056018279877,849415244220879029128342661379044401094086,33183567182852490835319899040193991,18243686587591431824131793075525755283320282569,466977911762006476343781212309861290228713744289111498,849415245194553544443146553105021904559563,8337242712914510846892438609368037095829627079839090679244,3825492039561880499453583271607204570624048721773595925966,28558900526089675608294316799991248,56377825827973983313361,86239034462082791847724436537073863443970664570322,2337458097758224101335254605268,308303093241988962637880789,2476177510334664025948669976022,996465749962644021962737251069021739818458,10526975425369165019254164976634620072929664478,1388477019642038119039463061381837851860447,2525685431496448285460955176417,64482214517930086880052348843776479902779123682686322541272550,310731571556855965977288167,236611995317859348409094714293526109672,308312980876996044913450473,6958387909897280020221501960649739465083985386,10225277223280415423052563871327168271781453755225259318768,285334240503053924632272369,1377623212418313820453000351643660018654709,85080896392745624008163101531878465017,706453361795629493976918227006749617717593049218260479]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 23463969210141005233506607351197229418795829301321133320793117718658848574281197198972929944926563938767727033202726739544540883244897394451552566362244167640400029649770130227757577416758846984813901090704952726975791761780768868139541440771684408878889516068699237436099045829782167850428638239904316713683392945446444869305622807392771167330863236207567774923010323296418317313694498656703577415679987440559764643331879309259167416800806024881467229680999132343418460642488663669203664640675307167588926801852176956483193581236066924139363216756972579181137841830360871922337421023427742100369899646384723869873770282064746092003206860625262258139595398524978376642882155497182017121157484275251476378648717473038941175838700667343933052162918182811942861194356725745311397607744326303652050031205653568203584123008102921538302163561478991551521434377334285721027871324294021688052997650924776756739059483348161367450754483304740045344049831559376561714441413557164599392553151995645534015496291714413584298970707063760821639935447545794776267932817834443147657635854230610109335129822596005939975135169008779142354829134444321099325986669288747151507410085178768435190698223189943418462024941855096347074855099998166698522708522958170513920913903144686256841886766329380628445766463183276391101237218257595334691002534726243751748880901296571894815839523027765934543055093620475526054918138932125016654852838018447310135465307513000615295236074849652371747389466664584836819190420446165680740022033129000329635581386759391170755563449533603736629612267249353761334898486381302599104733367299031258050526589628434706070380589342779951202806518922021012033011726982508652664950396945943933612221848338099917066306373327549746326037347725629987732335977043593778414603676585867031325602604361908089112815279295950611345003176076952539425445204232559193107326608137424301499541946988519600625236367403741745712179873700239683386850484817035890071004158741615620906235655430990460879957057162362991037584624778634580437771605673856167518533699254054603626862197413517788236204988613365202539754790338541394739160510039923666074492195614555891669460216632315849988005168818900554416830451021797053224774939618524873271796544891772723053962169194908856217870519262597987694102266354154314561163175165769297861831384084576667361548856057743388520167067027825348376794673644663987611060397457267803051474200308107441465700702900982377091620938869148765868499663302513328076740086360661366009450017920927651666078038915676450741040117832971394002968756370591127183467127810419375794497288335082134066325039531020852510690837600795117895893242404274031321076168196629263373418494740090799927898921595264797154492595770918352421574039073065070443591326387858986682102734462923552170067163732848095561147329294264473727817098235604966973956735568801183813375147556949989808569993520129219063104885354779926627069330951648047115350634038555836199784592160942248214441341473093506350660803827191816244080319981411578454356811496911403817367714733395635942202530101105011330859141805490932356175675949484887648877735360601808705506039219775454606932051151257274416927695232343255862430672482258668973431473920297625385630476043228068000385912768910197500304897248822298812536297853931708823784973207979929366159043661608310633938866126359470661048353245546687019757597266439073170464392698179883073063012032214314373979472831147761484440530501874918843581686568014294004421857332610078342014281153547179003316899549168143694996827054516126753485339889032041615602460670780030797027254642875857831867358601591160782925397707258349889610602945468363812470342819241804078721636751993499471940853709918863352226016002649402566806526683132586895352978841563329041332775945064)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28558900526089675608296524681813507,3060342538362460707106332810756,760349525727301224541858908696521229778240728164343780,297423351251339651318587365,32765309057824266592232,706453362241660762742220062002843384289192941122887657,2139382855178700727314318270442,270822407724497255390912492,7700179565895803602597160531975787409164541011238652616686,191033302783254999914651631,2466273990020326920764349259760,1822460534305670535827316449265,2386991416988733892787251748851,6302379018583496550775780060064916788726818648148946067446,3723878398533530315999117352951,1822468994720084232015351914489,51226790381955028985282906675929403387713829301590535139368959]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 63056511959658945340792635456271580106714529145778755249012373604419378941331702814975319527157394641963941615046459472793778656668506593849694732935531334306999597059730909186757336045182905232732659634569266654526806015470854984343658782880696811570690896694423727531597351740927647975071797604561625118900340955339804449689086110755989032631080242032688836470937142829842936509715287943188607408750696401503566434741842984601896489426589681006183184345392713244433101717882288200741566447227540468919093904340696530839434748453470729532420902908999381661172587240915937060964449965837147697254255375324780650452363254526905023322643752687695458386027733035647230671661838603397376368938240697052061027080172726574631546837298474282788551782021238976392249682161899810829249898107027409154726193782768973098086936971309586113596819008008012388532093397525611355972387112535174404209268518046687503959292274656908961117311758807788786001935425927416671630641828501988493032376081689037831877640042665275050240546466157196571277880603741204650239392199427649789274340247290857356509325143166458624523044552075660707121507847279486956280991238090341686468792540511476579226171158763164928809688300759873595413632481976131920325893581257214363394320211339515296940876724335847349488978016228586264443810156131036298472158606630181924260975219240080852214365049983175997734335643346391835372005459558686914333264342682658944467630242989014414076625432910439884643383971592784865641748865008512204139882750737013510567852398830098344990623405370785768304084482406992235832059571327768172808236567134892122446762641881506972874543274386670820063274230872997835142920722480921161502493000987444057679366386459578744274186089926851145418074954331366688511841449973605085442242068975531033439742576171807251779100740160781466929853419080343405685740121834042538978944981714724853617657292111033000575737113802688532640095735947545664263339937923363215219151429374139627490680224143454111169036266457438186833984755093620757957454289890198469262124700219804575213391725662997123823384319257588479546689106163419132691040992906091879243736733561589767097634850100948279575823330131834189114458249063898706286928211771679602163826416968631304260109693994192514400352091642787818732049064482405026743205039446129095616787139684519396128936484158893335381436940138822359782950712995829163610991433207280580269204624696600079032119894689459399852950720020723024106618881440951132305528041311568301452818432340411700470713646403372762052936028934304870348382111427416780183630979557567657914612572324755869804005917159488589255437956116258404385547846418834295333194432314249032312767211545366193094001266098514697697731244265164645267700173974113615247559142660667739590129557297654868710939766941186862019483700053553725754392604308760402311015009058101868394049)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11374539855195726504660818947939813897741934601,4040782583748739252703300100107,960859872355620429687499570189545714437863343667748883,213351479115639299944514897552012353563,162184315222353895374032518914072780901,1822468996195931855299094814822,1312271049091154754894178213048485594144873,18012919148377662056769283984924778,1682441102953482770619957652218176937107570,3549170796561997939,2129479336930903436314551296118,27156904261108635738232,18243686587590214473502777723064192782246813818,1355810576707077668085205784440556907012236,1017729823844438519232797892319090253212413308369576079,20690444833085301362569550825922704,769333376291930731295465842115558753413412529107771538,19148892559434359068941996992372883,37635321559668350361750,2337507670653596743769121792153,301057360662522765765615770,631603954388920033909855359428586725712027,165508034338052759654557145047929594013,103686598897603809198485245472714924197,212792345033652725940265127,11107110601842649133228726528562133847828734123,37635645818847963881644,156867484309427891331859207531239710895,526857098021566917632352698987930199820632818757345464,78929296037560259270398131107398646124748227879098,20852842771290977060072776491049150,3825492039561880499452253962452067051686267471092315791551,33059303885337755951298,1881890118967272017603240435907,1399410589551949245265327084017216603955399,1399410589551454052321699744050274311741647,304671740017608549830664400,156867727846851209610860233000726569170,1034583358044182888875039205315205367996627,91352327634603354250648010550761300794655812493524,103687085675436715280618546214857744598,90986952208937075152320577257858628452220400443608,11107023490220844523708526930742678531662029019,156867727846897155285223456461086925033,307092691448610669678829804,20203617472900190184652652403368175,1355801935913749249982271224376230893461745,939963325915015088207661197750950611470280885160517874,1018246480226163542641084596532119343997180,8163025648281520876060155956804362475112636679,8163025644958126308619445755287154937497002262,3825492039561880499453583271607204570623976637791278932249,88063681319883716211778064661058449545433199812935,15603905024176706594381677721377060775196389767685766415864818986213572427295157526914,3119763659953011008935938630047,1904772657012288117937257531592285954877836195106714581257607939878553139662430680,422942081396894364209542830437193123974340265100574722726768288229,188614860271737043738829286,8341475166012731741315765014935300633491546599,1604554069186609381551642419691,316484793153526164445298221342676224010032214018563886016026885832312643234848201110661586688624261637867150393614847]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 158021493319531023386561692206345232557812922937581955191669435157662912151429916923976076870323811661443606020810751109934655440027980707419178383827304066043533951039489148562131926238741879551954257651693422702167593031255431493418496928665175398899480510416675463274351341392365831648050757669738100198068300143863745891481422414829378119034932508877602229625245195210705342380413308166289533812689266370558302829613031867043914359850130833582839479171329231033318576048062681434006703636843947357236017356919128249436091815429627175970329787255369698281579359555271662575759841314638973302439962431951638954976263069363808877840448698229759822863209862583981124157067570045482916031496404791880995882642740785559280087440097798158947010242771486954002554723708257346203009249190893412218831786532781589341981949678860671443839260845908505945303321914328517564695886813323501731539233107210321665497403220538665902195491893688163745306982630030807668834457940142932950741724603681249962915779609433882397587081263176451616918185546485048805035005965713987669835132102982781702582828366445345374480585711564268100967460634004026289840898762063463508563889569663638976549491948289604741493920126978229041788209464127539444929056949058169963759385982394143835798672636835476598680131164872405818351637498255037597500960858640361807182214456688382279619602178349369132459590979478064290697100673001783378364268349233319136321011065419709694389309332396216041987481746426808660970089601752528294408103322630856136591006224160784712842137334266623263801682402213799072368500912531748092065349178437763934970387758463621338509745892724104907646440743593054578041656403740511907885040042861294264140834821528337833165523665913910532009068751520503789043119488828665478501156821934772443791566826914374216939793076450170980013079831746172765466226658555434114189955770169340762199270480754768803280698097807105614301081110462068761691348844753573794378608602837045927110025491768209738559318421208468104364865847680210900980298871060602959439354732221588723811642866914029587947828417405333826885090073350713203167092071271840451061168504138486219455918195015134831039346152981959415714073633353858140855152874801707859941636260152332988947697460333196084430720606652006946733033585122759267316933852323697684131825341174621444882785310421635118375318221967150403191939248080061427422844378958566310375762561900345579400487510901298701091079802236021861445762018319565848218136242253533083654156125465461112669318605624687277446117576271400360269396103491986888713006324013195449894044636565110401438052970503451463667828167272242841614193827235070704011679736341694545559810362976227248739712184533335931466931829709791245587877026101958629359535767043029757161001928682911183267820876603505074171276144510906932159850927379701556010966964532390438557678714271899950269254095006560675514537404739836860248953129423415501928422475512269058495212037042318873054634686351699582874446409308107636912549201833292777672424205179977647707745961580640463838112481282777097504284381046940)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [12750557961285807197040250387185525485944218148276551464111217706172627016114750379356257268146734,6302328130556559029363733172218407551150830383061665718831,1634276720863646549063301472820,37487135018548069376566,6302367045962083536015750254054271456787282560420099793571,160191122354913103394209757267808363172,287133369458513521128449748148562961063,3783299521305122723869572932265,3486222926243858164775181656749,7552605001837806743388847007772068647563304911937403560717,3825483055347323281070230066113280890452743019013804860193,7552605003298996148501587611277978923784805389357117809444,3763492480381156550302202995493,3825492039561880499452253962452067051538639448918831866662,31338357216344766802460828585561196973420178137859754251461415,422942081396894364209587453702338354475298334948070025085775127499,270824916932271175287972812,302259054529800367040472013,6302382011738849804461632659786958471525403837169339868112,1350403942564537838235371818403174439134164,160191122354867158310196391759728616406,20690415059655640668648183880983514,6302328130556559029363733172218417229493507186997930632155,422942081396894364209542775986694745797528636761927055107911590878,93181791834491388279041291454769348999771549737980,84572667184133758908071814718614886336591699368798992518554623]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 739756754229830258961501822657114040633908334652398552999398526690730139515675226206283591477061706944197707002687499462027172994556922889366708213573105052123345141720665302098540145132651206246242259470239816010568862942794324873976843930461482737851736717972444633855822382144200680780389286985512949783428197117823292604917123553401798716356474800934608476144545089159876108867322885415849818584177117614914343955330939234450761355960028682752670356678984676638163340912524863218454988083521242678291396286269381613648632093257142501078097625540797412292419321407682021749330184373189056799807456522159828334175100873458020015502223746133464832599895838334437769516787752145931245697594858292369917303129725630287819554664167908134271670505820446754434282813120636365940526789746615007815194201663030748520262646030776901008208438400865909371123233788700832188511074963514779893252849591769057930312101718888810285013621717435755749028868243721147072012370202852650067245190103185595980038793657274265218633312499389999619032863910214012454175864517810880961120193849544150304979549133919481932212191490878155803350283785837548528516114602438836236524133313575455726176108424111596074705015011760068319032917503670579015923968085766955725041892687438355397778403307546779266674197156742942140465706085161435120346205405696369831889548738278307576170009906696462531429941947020230929311857761766479549150703752224864641787830588456075245241973243678634622992704917566181230043729271513515223013335555871747467816924058020431303321323047251048970216322733703415668368691878650910634116028155010565171662353182737487428132663480648414334503052319019560269247607279956683415959219404167650035066247573864955991131795446377811893663047191442940191823461674985690473607240468903390697580378975685879315584206883540298924265802467241479700946310469864332729642265626121129946612495757123041683636611375160789865665970729921624769355072025368674468179264040739092134934707132575544580234956335599412023574127172440708293406833169795335425684333385455790479568119502141130604045425389043859911774871217804195813403062748208216617977468581865079933731172647493759576446324619272972483344417262933975727684344680547059423949823496369988241952976410699106144417496132916962889227306625719725290983255492884621137827467269005760949726414238357689814292776773889457055836851185774108325473616000007646660764755804659603335625699213000469203653068021735203728224454982085381733269854907889923194258057574624115713863480596623283739778657899298761104708894759645843983838486624033958503724163048114654655260810755131167782844332956108414542778870510148895083795405352186272861482900198702040426303696699993254854659252239140206353596725574892858189120966309469918195825987818809225219721509729055128431417898994776851332842075055626276718559303235455214478304266393798537439267407422716861337497241025976278756654095119147611320399274369354704)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2456294297195490198988742468674,769327164374579959639127584499317328021332799911765061,155537363788538061616839482492243027015,2109697680940103650995024864328,18986029086860712861601491963487307,696981374021465522821229679394197735482445,921948852941771990783885206435488008131082279213802574,769333375756609400691186921425808648989192595427959887,769333376514938183280772073530915936139896144167576656,769333375979720298516037118134058697596335468024046673,769333376247329240898404595832487316868115806095811666,35126762546024131372115,6302292210865442960214705509469040481013055253458346452052,31731696813386354173013,36750166096499361031254,34831578539479455081559,264782354121709476276446296,287751354254497071139169369,221258367852090647583958106,259946060457416992473523291,285340291827831633759872092,20203617472906831012519182473241693,425564321925098646422987870,18661936446234411487074318514267231,1257880076069948437562737534048,160191284693422927431077164956466947169,154207811066227980487726107126255199330,162184477422205975480544065952685106275,3367308141019678125708656026724,2198842669479695075289219245157,10385802025136883935279261779666023,10304672454427731124352693495112808,10142205125085246017967721440158825,10304702149267915897954249730958442,2227012522899196102722949822173450369967211,10385831787685474004658636735685740,1355841817540865734380164195224895850685549,59819560017913151027570184429605430382,1355841817540865734381934938523191705740399,10385851542738455350496855082738800,26043881727983312981501561618965617,1355837828396099185023013541350424353580146,85080896432375420562882314982115386483,165508440006055502898292060618570376308,1556464594883521386357452439841983091545925066928289973646388717878830900247018817687417660535,1257893376467573485131124581528,2466261898843615266239899640986,167502849996279049641658146160770851998,1257893374253964196285978584224,1257893372925798622978890540194,165506167970094456809701021045717083300,10304702135972683325216325318255782,1219655088395042812398844362936744595891368,112542584565837921279764741539048063485841340834986,960859872355598649622174636442047030644326957431596206,7850782543742163672717024169863427083123500208,297428516934256595875505329,3763488853160777663870545044658,1372184677047283867656652486919145144263859,221259253493999756571616436,10749993766391024086415186473684822071884784822,212686865177167964631703080961106027704,2545513032424336043826134099138,256315298033210503748822213,20852783340498275064686309718926535,849404609991016918944994226783648500360393,210375525024800368884131204,1399410589551463972768451295272976413238702,51628377710591225189020944533772385145028100591898740231382452,1267801731894731082500184090042,32321992601750800541126,2387034943335700335698604074441,51628966284663177819208506949442536320975637197124484461372907,51628377710591225188993719948061568797139929435829254887450096,10480941336975577071004116104506586334662217116998778808211746788807847834150812747393274919921151]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7389195254862463772362407457784334076729622726032465258606930478165320181690541973989174499943896651927354885597527407851434422793681824715623267760397831819857387699249641878597938001281719623206586083590530404144599820653502239548468231166548103461091278747250133508789619918950045075937702570295226821101535035096202463625806800119562367628868227392352305652670031166552068578684193986570879502062274276759622060934000253261231469901983162253776812495851553187754454147343322158133423134692627373170910035464184676426659329988699679465102014726676925746468563574414273132725092133983496176218484060324183833830302139582039801892452888054265041917798665701060474100523796264493927854046877006038456767622823797495705841316893258212089993585267467331699976921551589889560751784914319787809401635863509640886813530525113592406983277507691132173154836882575149128252611989633465879775968887454907642025296764248444778877117456027908152048536891931824769163615708113115466037363509293258321223065783634386313755473118394500322264144424949939755840059229345528738384838916538570079493909469776080436393006623735798638482958417872914950128255945137393505832519707657217033609068348765786055778972618544961921489803517790559215380686396571136256991107694016513297302525821339901860597201160632386300080798343224202923676245175051032536090853275964111590843485068331388578567494190148526269821961784156851459868027484534747717313399810217748337789175172335937439440381688371675664369688433505752329533932959754993090443680774165356300734991927611823700473272871534113924972349664622031215001868888935106333046419914152461629315721974029215424131398149987492938594323286632061518542863491217820714027586431640704259614194153083208454889497774407932830812714100231848935676389970960516180591777946810226718595056550131941879193060643816369112754494171847479826736555428165138107162766304560654583332086618842015437833313764842515602313346401428227696020355343721365065658564575094356767621877840697952673069297061753902675039419730758917792279924445180999424042701781805347563074760607171607064101172072972395620239750023962854699546945624731190565336457057634115005897545991685316719344761414376446197724962486900704187657386378121655651392703303831064104019015268887508178740143769770084901592899309022394306391926128442512381193969930538089870550058135683248264297322322416638920829502768819646082911822658559537625101975744122920678442623746831867586994627822391168786785094075579871075600453635763665891474229113716645839977840318280285007078143674239310261182020958183804435109993360591430369920938913021250777154705464645911621558695363393868439290279935509483175961991016804409351329169670347931484749077820899577091581699028054505383498644129178952560254390239216488685124692415245400471485502942353676883621221657728215389428588277065710038968613499169510911957746701962481572694254272510045118461061032214997475896425134819689367526384310375259657109354569863141913530645499952794630334472673833788850292362428540481383168041069252860633244348204417989813244765156445200990977781190738817713036802899088090523619089336816)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [290164629966060217620407905,669752798192495387308341656812273738720876,155536227834967902260212982032114787962,137394891865125884497274740730019851660523482162812,3109852884902137712962876286589,93911471977828523793493732131549073561082617800320,90989360983443085162421121970667919586430785824390,151545622566535788097112253236117776007,1285060426521840917223159052494453521688205,706470171562447216413640861775101876545089741851076241,286547594045645034651264658,20851555143166784464357026191287990,3109856504005696963595315095244,207957673385571110534653645,19064721194050355421545733607672939817907760903369219211099610594066380017173030381301,2367221859996695764190116357956,259947093583189105867466565,166173459780896683451999504693614683974,30911660040108546434440618560202569,210374344433162057138317130,11329998236548068776578957245798486082864424786,2297893584083135722607916263263,33797804220431612356448,15603845727770625298958839545136226938227712972693350087748551162908505900223896102756,28383378342703997578481675806534935626145954053251941490091222061938517861,224882634860178119077832598,6302331123711912283043604813698526169425308593447553083385,1312271049172284393308785020851666335705085,1399408595628736808675595737652179434776575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 720528135682757130137231045172185221174438508384177768012110125143660343415561389912373241217989083086210746082332209622013149019306215143112211329435418584427767757729889824360533516741584501775523957855652546926018150290483606670701052582404901203585843104050047136645990884636148144300606670552332198692323291407247614117208524711027799416571366747200560656216291841209785233603206576400315787218831994525474921022222546376243051143318572407191158543318345050251611891741396901156136691615389078969651507900083703136360617351876786743007989750967026055293376492484869451636928091047049000223247788822719328339050276322324914153928111647477513348872563847323582561308627284174059646062565085234527034332255727115305421661207413277563512971223994558679580366320409686836693488858045063048026438028006722427889908701433525713327502338847444662766622884593517551787858170615520945554495310034659764464240297281329410268647181520447016084425787761718431677297787925611699971297938348640379184364767121551720459900015622551778386763223769764128501168319978999978319064357047496424370324032689985548527114620242528069713129090178586576276625107845871789853729473291140378159159867670119017666417757428113920208074438379343863898348508994841051804285099524266691555027448086718083779925563276196981801094921297750775491038688865312500667223581305861474488763685300843293863502282547414446204926536947052849955630892197124585242362001449142608335720141463939636160381127556214438540186150194167424913340363837057172023445846282827223510791089224630885614922383683667216462384706188979532053858247926025862889938344026282004929926036338139270700164415595923112998020251177314373309741173776109956174919891551409600533469735261033600954185673276078478360921715987898421461522779999993709731683435024346399793388099897170741871680847486023197333608852563500119617356683459802621017827759888048355662350508394114495386974582039280480040994271761258478857210959353420692979275592968215761406122882204207200209551920625843111449793456851318540784775615189746311210966921030069710990703782516838191559909141409448517973459923592082510957818010780037295887322652871799127072603364938574411105013437215752080449015510028234770532001294534487643096655397706820929847119572939732438206450639937712583510359245910799305110364109930700742896137070895255333208289055961616197312954185287174485578002139449738706930224091970722494814970405846108383959303648567124349565463015266986606747270767940927785654498869307382781771536274135889834635122521600064067226611443735155204404533523152709753299800602938126924911945478438438695412318239733096591099351311935619338227009838410849362190725101614963459421753847502283690224751628736523128930770156184264088426005058137462520824134215658056041767410551406046924144699983251652686942456130549657576870370920577917639190167579141640642357164694410808356513888261049849260774813888412219639220090135044069073)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [270821816563995774673397936,2545513033014703918377827084596,1881894954818214494106166962487,1881894954818214500703236729144,2416739461273719729719708133692,2297839181092961383599183145279,18824027328157957710540156440848704,12133042793893494673844923473066356216504133953,93911471977828522657649030566440497762852412467526,37634672962157171812680,28383418785915007419083779891367504520706665518934047032217103444051110217,2981114375552940355938724456778,26043881732820639573445169344817483,1047161832470262004189736457629555156181998217471290772142546250164368621298425353022655572321,20690494353107233696643382552439138,88066090088961827920267897758482594910057305876836,84415795527901875935450168539399760230,5709671416650001182430174320750046927195122023,1388477019642008408478520212255240272882027,18422615200298553850285640030299149463544998253,11374741344233143026665970424520516869722548592,1350403942564537838235371818387785034738033,2525699947904433569438148831602,340167645135424327213836694863497802151988684378350211413738560619978335070582,31583672463447324010871,1361292982525184873510027553890273642752379,425574947808184233476794748,31731822944967077964158,419654286280940115933173631731898747582434223721605469794108057993,169491742517500391765453805984781576590,1328622551013761495000039131085797730429328,85080734143383199721626390246577940882,2047347418577496177410013833326671870896532,93180944319081497577193162965064034000195044649372,19229834001948184766542715505781151,5122918105059952456232902233188321346242247417017970273504934437792167,5910009275019545212904908208135164281496153013660848892329,2387034944959824495105736059308,1399410588902951807640908796731799095880109,422945898291684050687276311218254659972402045923915340163371116979,763344508180630834655385001966659083182186337988913595,8578361954807923187013214655232730171703245165967511268909700226354902798272224831976524437400063]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2160096599776553438828183259554433599350136235909252258692036823529583969541552967905026101690391724185825703727079558763863771602566627104736289379466549479921622461501480898824388446042498889779181009745640929672264042082642098598118755199441096574993193147442327922636828234545376564612561332620336691320096565026046953272461921662756443380656726383076901278695857446744077262218582750744641840335615067111948053717875545781231828068756709030880305605662790535632223870317151031265371355064495184457805469050080081571195199861517927641666930343404620214653264442788614299814361731044611807927336351827478355920367260868798624532015565480660189352942020533128075317460922844997777303827553316293433805352613594748382468613450192699279179605006005839849335283826619195378255990065048870311551025570065066351025386155239552365060147881045214227309394432722589562325045013281281227937955830342480520152256321743459549545769716213776649493994336197199923002946924635435540792687302517037417226031231950300922092466354840867289043496829368976023587445906108000484864333339631708916598638936064172628250852248746180382453318232533299338207335201465633126999102312691704715646073224556184209544953278194862945723219064119392148192314185952634626289320558942653292956454323794238804331465647035772589378637336716463689071923454818362762607513933417592694157065035645220494362929184013429850659193662694496317808696837193331543625173988461446988191549888347196653490096756446385852491324830692358067719317601929041340537726232894221614839841714724596331301040909718013499185348320284165504134519897048489802374808438951842243147383249568579286181209141976228025203062842329237268143165268206341261221616412923088074516336098956651370768498199009080313748022591913884643764676162002694731485385644983100924303196208830480676581894729667053478128523881540512497108575519625352275977455925476839845919214430296000457560810764760232825427788006615864610916082259054154000353700765171656746390531803300271073848324332190666367239382876253261297783965766807907005429613108748350611491628963358506791378974116353134889252168970442175818903372189172351046300116926003917903877064740058059063280157530061933643996428223234647349143833154631001618291902637105671598471195260572021898834439660420727846350853108125480094931447953251625802017445843627414699661021886515127590122403966211933308670626311700776071800070242995196092926578078127130117617618622151790042516350192328076956078404612607240395368164650221831893380627910972435746095005479237651472577209745914361772899139868196504585165607920668249914153399712961348638918654885085643292852127942586237386971004657039711363851253241235894939960917171972623121241087587632962290954753471220262028386233330241284554817393695082079650021849084282403570682565020856899275247061298280605178273265530971301718000030226913295154504203635632440096200021169657948565928252158302265934956104119005686216919298189388720545414708203464)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51629137975060916522983240666920293273885660793425544004643547,64313610598335804806897861999521176694530398432013,422945898291699028157304569047793208090756840022921438472377871332,754365772113332378876609190552888327739582618543008747,19148892559435392591072655009000428,227992844141242737385381224197896545423600498538568546076868299308460321647601,212694653929521725426691159793784597490,1026789483171226857166247074739232517026750912532748276091574099091826082693719049000541072378,3397358121592443248411733272683920391329037651620105767072890075589631]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3686441047199475309149632326369144214220753163506169464190445839124052984738843047696927284515478417156530718377025840473041087359904138986394681767556691887552555609387121016417985402167332088256260364514839657118976335858360579067126157600332852873296100658129799564572136037423669334155973719047520894209935452581119327154785491530744462316410533157098531654010956629618519785454126610300616850137933065251421362125657542926449301100008515424874369712897555790168809627902481046259953028469045619942079744929165010401819197905527712075588566944003094343333848007529367724001725649319912130995864774251901146488777974588216552922047428450071208614931792965585757627794573919166201107496326191674944151966071099208048967131655234781500209218285830525735749258528251440057017335165864990830056423872466776139391278747936209363996009683889264218420542510570545530016742236622215741620587142952393700854394042469406014904782814287631382801950511634596710360768498816018168087081086712160813546618293469532409872774521056016394951158980917563683849821303373602813475153128006562751738116677781759480094159790843218037250623145393703484504268436834892325754718766243367332093384459012895311838208415536680012887415167585351425223315570999407709145731872196799173852758899919412050207669758680707962238054776356953749591446431883220032513510548698613316826283432954684879961282691678578415255554941463731955196233895031772726342911599576926531446889752929308774274671870619271106821355347637591670247094367173789301449792817698181285709910452150161708297128848434782666914659084483410814592039144288047120421178909533397114425868544882870776716814652914221812647596677413756764182033676785218999364358114321672650648198575337473553239546508270733988039264496179322138486552251847153443928872009130188806551738050370363052282099989438254805500373293170661610859403204551987245223009122070541689528500855597298911888983299436245995764465322378357805006685322459137754096874311756546280698782470247190355362774870592478093774697400498895095480574132444052292666334647902604829927225632278324030639930903400644207950879456798676754062668211214902701306725372453824477023955604526978561368387745760065361247928112752325180946255267668417979359587812281414637374248091785597016453443953370011034783308290797568088200983474644700138382227707347689181294536298795041011123044156401328842073276186900557617732134464812652116846381772029082727301125250190851138966719341933809881939324178540453427519305853792035826613771631591046487773135356018415586007889631642916697395531509159637268853004697244614706657211881930917133547743973204057424883352143231463601429574922239055329795613530808767317298387405813979039337929834787432309414855679827848848888626581847325463496829010007158857883714095943436)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [33945342142024709745720,31140950614475461438570,10973240797101630572086985925557503430237105261,769334107756503947422177657397041682120933947449683097,34535710009978527067344,299844891680778949317242116,6302385006721303286496977620473664979263311241367453052182,163514598081719703038884139146092096791,28383418767816065011286367964687516316760172341777922341557662260447292759,11463971544289329958517815247994785459852717404,1904778991159338943508138131216421213353042015282157184726325815869645057040461201,422945898291684058725758345770272639440978793527188844183200607660,422945898291684050687276311214932239020025312430356325499566697953,422945898291684055072004252443015343931766711736481295043369250299,50624679118714077630617149165767376263514607558343112811752959]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 272369906667830039306189049566054032830056008351795049938692102720273851588823039256599404884228448112191443864740340781537993284961489547487317887549114577969422871177848902443131639585628397866948455122056458696381220257260650137524761014066745144571459338733887737842751828477247851563547142479974492166914099395346703799282288734863117701719465434644020244210914568315207933795399113653828590719537249633775449757798910115989949434531008966048969347831312135960317618598681674132888750566266803846541201050102552247999379141043574987517343515366493028399407502470527396577439575468374095182300971570206443909407737497954696368453313955222734887179837549556239933101423091671674341402805322010473383508730764944462007795646770912795432756207649125309590908161940315364310187549040189997930043078188077919425748574830996728553167720895124698450842543013336095123870502073443278386985250358573078409688816016496257268093451870361307072457583015134778127439645324963352427074386691367797037291796895443553323445989312458330966196603719648810493942733617488560083985954806933720882232342865061444968002758067111330719083125071533396396348820508135724125423437690183720413745242747105683343658538487900319886152665935512848037518955222951169796703145060512560231592233838481535780638745936161071542653778342556051611047153408580281806344783099575339310963011425883646209417718733774914705042306402285197042092113592447013981714741413355156293090128302967658548038761074342311416231021380937368555640669320075593873751752624319773401406315199915327554180603057390911720418067048788783491142068334630822904047248076362076016569182617279831665338190600331604462366224085032720130008557489395161819987597820151515858599983934386181805556036968005811478414704719826310013144765074431465943427547298771504618977982064426999427405642406266288034508249350148746207367273863600796780412686081082668609980848484554168912440019503048978056211665203092990909033660545371848475864470323362855174190821435751766145156836496771093288008692185561926988646657091524102827597693241520007514827369191503304020945444213583974026485797642325243389449194746058668517497716048018186674443572856198611448239249818108619644250801737911964420489059806325670197402761541008699634436372062442353149703126079579575515042552776807174669438959949091102423652329481370995504953924382682236674115007085869128357471915074172587317206866085548038751144853803099034169388958487860604748787363501143636340758644684373963572395875299247860513513056494873692675919726976832679753792973508750171774668342568737039455419030440579510275728872853733913028760679310192653886101999248654218036976867062014322456450587900896296339305550037216430891349827703581208100794061365186552241033036127149556313251226901568350406839899603893614073207115673252116252737716)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6302385006721080104817097056134512218209535114286803594813,2270515502262327715239166976312189195300428,270825064560115206143389289,10225277227665946250998155351706396094204218457600857157244,51629137975064204901667235198486320889401472411515164203822812,2069065681615862216261681366424210197327585,232516966545959077599409525765045336194964152061688148025276131368470160748276,696981373615856914604979621026630468972466,422945898291725966554458001637695517391430572882570177293902032848,6032572997135707813558416961299435184316642127061923540949,95651932087476374980978056676243046932716051866217923099768134050477865859477655283881054218915271693595028646859141889331113172119061409791]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 799269652440677286267408701159177319367021439973934116899294359987311183482812309132546779416857174689466537015906313142726585831584972475443860191832964945371020780225077851209482912043324639222854080478983155399557896191312163890296246943201424471362203896007951778842122971101357477345272753003875205333145217316879431078362848265000305312292050967447751151769459702945466299198453064440150665003327212797373202000149935553943803373391869342219303472622279667506404618887192711999888193349906989333469869837332215771926370119480786101155963459083894141354169365566327895041124002659006016969555177001825047541896626213113960328069176919600201201557074020180235935280829874504560905290737151380491253376750259693968725790051865487595126716810518896002663235958925519603589146801393839066848530885481376017420257956348742020585675017608979435987737242912769184199014079586488658737396553606080122150557317570108931277836203985052856228590394545290963612943684924187203174220834503575765891619503800254182638307104571800695128359656568225209969015383823933320952733485081749330013931263353210798527499910283444440724839593242872046001652792704135964647562696128122288462389685987034606928296877514442794556452657887186582655021903639343573961386631068383858432989243558662962449030585855598836988981816211657493423390071274655185685370869737857883445121401526477957477140532365978817001921418883650008947726668178973919501463602058395055522821069533995244199199203210186457860779455976206954274831430860403473732331412070567915728599892051104455683476395529692047333736668500880371598501652390728459353960333439177476278408447310087347333697480610102283792591329185435476250824215465487580009474651324338036191185837988813433694983189016844769260941792456084534348577807574022782264163854033371694912346560406382775565266488821039637802775226814471777392104689281289229417415830042272148917274508043729904236354865796762903401326458794965578199183006770613602494560539448887679818892513699989443495511339432965671947968251973856617595427663839097935363321521419118721476385169081003664248053058848209962504947210872675903848336586025080957056644808448420633973317463728078431835417438326885685232283901297683329849788254828875594177379617296254387224426830356606882719467205261231373583561806929284933996911527293396277617552927118647824775234385294805094157758328375867361611990581940322309900041188465621329401990953710395978654231941346973999803250012689910188435482514002434429357670898703908255560627133247479488387737698920231398386527462233986984533388942280590952050189320957439549578627158293220402372964121197356476675885576059136388805816890753632926999626289963077966320443669626454295433419372171747780064095398266714235153804468513689590919637134850553713315527448554775730778837313637330559096733976)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6302385006721704699910551171690212622192218911874560700481,6302385006721080273600474443507234206666591038844101865538,1219710258334838891068355997659837873008711,166173459780907564964967657078699667532,30992789678531565876365894257455183,691536856232048340511687632346929394364496,3060294170850177880286506004561,287759176754980183470485586,1881894955851250196423620636755,10304702164988673973479291074097271,13738614884112323591213040940630983244822229113,1388518230497209830032462206716756895019132,769333375979720298516036949721013682529610109941592191,30830530401702795198710924717502593,37634745028553745444994,122303256102468868907311967960690471043,212686865177167964631703080961911337093,93911471977828522657649030566440425685467165241478,24989077562166415892116873770610823,3109852876785516261938224771209,228514579497248373164880010,304677644146900954252750987,217631442927400348351377548,34535439787401395220621,275661653156333624854229134,204332816153739643618996367,276868955662456549825982608,291377246161510411371688081,284125167019377330106544274,769333375756609400691186753012763633922467237345505427,305886127208576210755793044,286543313806511767808782485,228512217863613990256390294,228512218025776562190561431,226094366350518506822185112,769333376514938183280771905117870921073170786085122201,769333376247329240898404427419442301801390448013357210,204332816027588276517744795,470295165979245865286643874,484802275814621415383117987,489637979093079932081942692,494473682371538448780767397,479966572536162898684293286,4050728415875548197670886125738,34535601934582582522027,1219675692970569363912616269401430289985708,103687085863608437250440745890395893933,20527680413850603741339889093718190,167502849996206510107624234128409145519,2227012522899196102722507046272484470501553,103687086180544057488402615574175854770,706470171562447216413640861775101286195216366611345587,34978161645170424459444,270825063190952745406738614,12657055529492652490049468441440439,436445243030036248394870969,3109777922941762106782305300673,103688871230718832227111657741396881604,12657233855728945638843095019827397,12657273474646496237167986518143174,12657273474646496777626333840224455,470295167204352521776541897,493264757849096867300651210,478757648013721317204177099,475130870554877429680058573,12657273474646496345280767196278991,6958513137132025882767822031461803688720478417,14317927842670658970193860416030411426120904915,493264758227463006600442069,137388112438585531025461633483863316099275082051799,13738108470168292385099605145562979647303233753,1677015193787782211300204988976565635035355,103688871290144790111236274634217107676,6958529484644803921095469570617027793116868832,103689925836745323293311094209580511458,2416734624242149630103517409546,34535439787402737398027,30830530399284500837718460707811596,12657273481902561029092044146880782,103688871290144790553958132403246346511,3109834742898240070094595469585,10385792149422749001145461331374358,748378731548155945006366071413098207939578939913449755,3050356800613450082207563690269,295012731564574978445979934,25962752021863400093065534578929951,103688384165634261921698070579078377761,270822703088575216857526562,154205377107742435687897043001334968612,20203666934892059197184428911505723,504136972811484594760495420,278084522940441690993733952,2278080503253122459715570118977,37189807122656219541826,2387027691404276312178948976963,301058836402119036642308420,308303683645916501410689349,280504588657459513487667526,3486192698523052831414101717319,422945295910596811450610978586072896401806162006878114745481572680,28383230043253283019307360700238405938858359783686339270234847228524900681,25962742157029449979542805238559050,6958513147102777561948743511793295460299223373,1350403942564537838235371602210602991923534,85079273245348761317871070309357367631,1339506933239945138193621799231560516809040,1260175407458020009634346015961434478114305857215574357,308311653486127635640922456,156867727846904408840717657774124085594,301058836456188620181385563,2387036148129485328607315800412,85080409377202842645930999019253576029,26043228021892487421968038851883359,1312271049091154754894178213048490157551970,10304662511008142319449672326230371,103688871290143580890268754824078963044,36602375933722696135015,33945864616753132089706,4314014406414307530461643773430304428470274315910950566239239280669038,218840516320954376820502895,168832401361747612267295194018445668720,36454369571815103017330,7651967068243752784372426369792775898937931587771188745829767443619929909748223960812701939256216453292569044,422944290936705220320547208982800951599993358985031118352378900952,51628377710591224564556501561461458396477206992418261636624857,75733257627905916640257316690146801982036667033177987008573926,842231521666175051950849308773309483784962804826094722294627915795055626890922487918232917484687757947391]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 77852295367552317144874276692365442528532417015210068935099784610551764196996950535465916100801318201179595239473954822507700501866169096701298111335909532089663009827443844547964963000538462442944899357134974941049340684672110604933871369477253321869881621465741662640188336766480966943891648036754869301042697516131240446115164440325291892483360893271600028498839528617618903874160422369299349481211060827232104235490213330213335642524174548652984300671910501776103208657949440749712157403324083000315541617107757091635376235062394358336266611710791706685284273169944049674348639526554093860880198492148287166941074303667483207904571036938021527765682895332591370545908304758740110306773811066663925619309375554876761280116388604432442158804500321111858809631921412445619200226508309937777582358002512069647939830937613880185678554080975834221158757418191394247781517957734620107839931942811009633087070214960211724004551773817377736760238522629216835355961511430142740081092102178449898069332822262424780982013849475992928682873664356539612323018659450507180748830366461716227525956928579527390215345039610655450145312830586998058467280270261810001661765502111152575799947313592966488968971260069764397539479408833074125456965984901100708712880120498246276322859812226246831131947083550893863414506472575019341207375751616373945350262241086386077288657940092788256649984751993511938220541974941080385380023132170664878081440008768436562317666108951423201012160243512853757977649741422663890516588135174838539155259544763720736484297917687506235580720598619756783663245769651009235724462547556667164823080481130333237069626453516923181740150762328640211561113685229930796413454847639350696390107181896245094180386490820087856852518402481171085555123540850070263102749445837555844226766175160751685715561059552224264933664419693381736527101840207301407241253790393222411297298472934376996641747627705227290842242047547223967641027871437184125597675851909246802683717311125537429694918232125494621490740604258143442650786940447246904920381542268143144505494432871486394225018120804533206096374880576366206129370595630196678063254985354056332786326168445615773424266955837811429761888895621426565273439402590991506194121702099684912317081900030811266776686470436848258713647035994785254147574334897862661786215054750043014040305781147354645769643816354553815775719662521007085818529642667616099054900781300652627337188115235079963179639349162495308285927470874771173533270445230241366472233560661881385428437472219226982674192553904752581652476852793908930703122995333854384954204020927324220640272074520391154910528560126600191539780042201103855770225421925924075202131908462487270147126750868789673245780694305751038271018622755829136791113102759257809497534501617034455710244430902260779527936891238919863980763935358552900131577538019944870347018435784122590636710124463798583481970528155097302233654313039985810696884308068305396149032667012120825059308424898198130696603582230205902867999741420526816685439517137555484281852472676515138048897531027801936561730184981950675129447483911963774489574535878280052570983926364748209889613802581249417211909079305456724406923927624973601292728581089582667457705037142387819621360861081860793244111651350452450642287581144576998237362324415028745311660312355679612657490102740132132445556620528360995272464465747919734633698164695187714122805217112446997685250842788)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [114734836700577810246027525562537708100019487388227,93912497986338210402956152335332298480438530159304,34536232493501968691913,278084375564744243287044811,301058098604442262080205517,2278051484457920588011283559118,10750222466051739950345990006510078870774756051,84416120086082913803342902408424960725,10385831735697826784412456428417751,86239034614556544972368269259655918705180991697625,5709682305021128614982271691762444252172268250,849400620197470794904557788700106402443995,769333375756680179423506308213164015840813045133488865,3109815400085126236027799712482,301056475002731200464696036,20203558051784798082615562795365093,20203637279947312346953156339315430,57451860508437720357186350949045478450300972969579536705991402,160186821959136143689928186905718829803,1312251110671217981156084782049973125395180,160186822008662208479950463254288806638,696981374102783342633197795423546388787952,253228319048638126180440218127293559541,2525689059306906763283541832438,301056475002605855333823223,270832296386490006026203896,291385511113531983544595193,88066000864200967174638616466906299926921001972488,291386101679666072031998730,32470161148235592413964,297423793991242603572081421,257525109368818199826412306,15416493386689754228425211498803987,2297874244812247170029719925524,85080734004695224972547160525899838238,31338430794094410364947687614224326265729147000068661813457729,2832481768008691151386056274755,27009258244327043117893,71516099415095847000733689801476717289330547672445714677904201,14317927847324904136081614545249567292070343502,6302292201000083878991748290607544438015265150579438924623,9471459526962914400897443599166796685683151699865738328963511285334723304230784742243,1904774467699542311440290481528308510079795646707258705212746573546881911062672258,31338430776125246797136931929963970752784658561048670032933785,696981371668389068341547059902327607145374,118395950399195983826317429840086650120174567568292,2416734624242149627904492614567,2387027685648748032800162624425,20203092521039620264587282986447786,281713513450128059401122731,422939670205163311632846866238668593553992541086906596302216803254,506862814016546059298854201504238757653618093347027777642088412096,2270467642266004426048732113897487548068810,57004228925817505717906499602666406821731595236310,84416120086082913803378940003683939288,19554540751509311605317557690446809,3763492480381408793662777603035,3825489046408489967257480928039757416005073100521520116724,1355845139393455016202705021303807718339573,2060180081139954184440602866679,2387028893689268060276178301945,10385851615280202795499763614626811,310731571484798371939365884,1812540086520867431428037424125,2052686927436603809432172365141155892737022,1742349410751839059746091941651607483986943]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4223447667360815672681795301873716792598633924823238662584614010861730921783880657461803045669827431437347761297733247028041055309679020136899476582594373878003547997534812318557605115880683373937954762176939506445287018515824685592429671792501625126517984050024441981247799755157048707193602437823607814724809727993216908086432642014147731357215678362313181825641087628232262001039028749495147447274691023541927269279025376190035506491340487746930719349027127310528128408510472187654583983965022822238148944170048918491673034733933693586971477421044739827991265275912810437402004506959968380804656510658598015648546369653649423205924720389700871656852192777117901130998060448856179034775349655571439366206466575039615260550531143857460300258369418451121081075054331293160317749843131403697371752718392214370638412713575128365323528065261220455572130731322645389324299191081440986551072893668233000076028483329989201223513704042438098503863329340472402097630289404419430981854615766086598579622379155847843160099807591921303482207580642943474251946667102893135961804925422745631774758319886378331774921961346172724377742414905416014747349532229501853102352263957315821729120296747135670626738980633598974296454417013247615281231876319984327818943714375758703980117788355762238734189323692187203231583112515334326862526105946436860169426731193795649614158946748925239943885481155432067149563182549782335001531827934146879505735851092158408813897270039719476413379751640072587917699689036411360630222910122680250365340405483331739004419192744011221700051892401638062669718680082412359801734320792543945532730176079786511127729354743358875494751537335238156017430382448276264785222491812684476466255717709116535702355017383423385867046325364499280320453587110697493860746431053020208463379204649340101294753170527839064480742803504889685629434259121490919418164874156255215393624925204886646777068616458500722197532124654479212201954120720377582866752695940294985606683998842240047970128774773449194199237029879111093197152778945849296123248188521028267929669685052151022239492987987659294953781240489495020459029197053360366193761592127077101194036476328796598732551777612633779695669650540326376137429797618676773618286069999710263110159885261059675323938193635505959096072688851306107572510952418267658638498553894658088823534056294516393015206288699466412965574405755791205962094044008002925608047049510351352792718084812239639738973353297759299087074866607277994839154914950099859384071902196988357790921570478896871382695649107725127351674184060120650627490883517376630364991014552817192124632091729887728321924418436583059829603226345084312849662287383311408903364919014867744444656418050790117190574130604166299567973925115908110946939875405966877411833870041102545916051358443543392289099178189873532830450210886561990131629966498703550338996043518536066248908384385753111573994491420577643973251335105216554150517202316436685813763968609897879629354520335869375600570329214350145232554579854952033681916979718432024)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51629064439218369482004177271285123652780876999166308108874791,1125483417096892667501963480402401570029302274803512483,849429868568795909871874666670805186557092,11240621053782447811093171328805146005700261029,310731571556855965977294003,310729210013326560965047476,310729209580980996737479861,214004812880269489132680375,301056917940636395470992568,301056916859772484902073529,308311358410126099634599099,308311358338068505596671164,93912765595280592770404087003336466126207221380285,310731571556855965977294014,310731276336893192586540223,281709381379455548461561024,310729209004520244434056385,214004812880342075153724610,18824344278290913245932791922570435,1399410589633207689896656484250169757283524,310731571484798371939366085,310731571484798371939366087,310731571556855965977294025,2287990063621260684822225761483,769334106730538963967820837565336625295050443940836556,769334106507357284087256498412575571518923363291378893,769334107131952377541372054112979554202720951048484046,310731571484798371939366096,121639047822096752981708722258123306194,133602343173076241133681646658000925907,121638642104573993119220874772873098452,286549217611292103064564949,86238945395231562683230582786031555944873802478806,301056917670420417828762839,1355829185899048371095146691660087431148760,170826487863568599878642341083568026842,18824344281917985852681858799514843,154205377038402077009178565509005587676,121638642104572784193401174363537814749,14848397721884069474771456943338718,121638804423277988847380559706566046943,162184396411415850308185272351963624672,9991583276816121361934601397013557711574185185,232516635356471205513165395924094953894654017384363450760944773432899667899624,3464721778320697848896281528205395049507574692567056095928570925069546,3464772801015015554086279170370150021565460118907707530504074492261639,422939670205163311632846866230026421081153393532770221080800277803,769334106507357281426853207300707621717791752166716748,769334106507357281428151311279101943729067743601636746,51629138007992567541551140737401436542222640971526802374538646,422945897874773427843276453204549938044909475131349963224084526494,3464767859680529457690816503394706269433794877678868613358176263091619,51629137996011176048276629084335458213070862325874537089873396,290418864061215282092065084379189539462299138845030002295659577216385717941753,742392420484825780364039269493577293176867068647224828,210376115320593133255669245,1388508924765275834131073898384705834300927]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2156165164276430212608733842786475524820773643667486728726088820523415973126812257088274417272685620445771563780863374271139302875249921845665134738059385614024140686809075179912125541742172697764759001131598843603515645110462423023499129804965619925622250152038663232814799376235738611544681401390920177702078335360717760701513775862942881435789032885492482605746386067514627658901865087545232356026053058657090731027303135597837318829816548702185538609781527867997277379099983306331962934459447495279190521957667439119522639701144470250836772727025119672621375469157887102294202738063164368630594981683191585155281865614833059062088019591198274956298967985894384262675791896609573672940588328044763055010128639724537844120101742754817573281260352006913592432185312054039759253881550762776658388190782347542420364900310438226736218211903159609985483217250316513949806001817948555264013883307098124129761136628377605993144544268822509072223273824740916740459471983881334347854587645044508694667774163966525144095601531113821673595060584982301761705168788944985699990781321537294539328644816252848139617286948459529060102048799644492628717514417043115077796584186938565763412020393104620294545198824569403688321142142232153217673155376583385509660306560111438937853712976445921947739967082468093806848079582035333884557906907334922073914328301084878526457024711834679844426376622686582493898740192592165705110398081628607128121834209695616566117756497823134182258696957113637732125413904151547575716915389502864420386181185909762260100703454179197806161201606024412065980308956408634243792404775381273236837862200054671855425787237434481179164699898467498092181003618830240916563559079171627940926943905988165261971599774287059716917039299577275575587695299846563051718926925308363405483869508980959265260757141341188378770097908506168357066677839764544563031658503078336268956641726393115589663791559623862383001733194141545187942445241415526798101987966623151241970293795184617826742962498208648584280775290107972528006212159737419078281434477974480552917446461815203275529655541523261353980135603243779556331452501260714805480521439024692702077122163889870181096747876716304370694524978196878363052363821990240125296368490735704922779600584982397836741137110282680616440173793188434529610955389292514662795913336488428909756681019104409580553314758801975769184516106610757704489562138604842139185213017910017348785312713492216969515236676804517745716662664639232411297707048224726321735941045066210000813786223291587153459369944627722473092734008039892876572901739727578283390704377281232310604193249071152038007306444025359913998194440631242972828173822886625012180076979915912169087056649797889306650015893569488893051267531032138115205144724539718733093549516848399566634534225137797010426032559858287316128480332388993161930142389023240489477099963439008611521060834005673440356156144720854500851789243555813505626070474051411746955484040394579918448456043802440205844807925507147167858785638322182438057769788650938590766935180590337206444900474167293)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93912854798261386892926416906824660854222625847013,1904776277061405053949076316765467742775039227641329979651074022911424108723844840,20203637279942884876145298806552298,1355847134209004350923983900707865578321651,36750094003724708787956,84416120086082913803270827221932488437,3486193909219849949115162048247,166837911370948624619168102852470912761,406215605348722648052938490,696965421338087839006106409514704732927739,278658067821168882657867788912857666746410041497237131344200845923318457579270,15173054939335924514965405270161162,90623360946338500466315861691114514625012232501004,2416723743319369188481472018191,769334106819741944761943330131479498385643889964758802,769334106507460733250195050949579060650221021093050355,11240936874371349552784438481594330471210235892,70273941125641844712487314374298308786663158539929629072981688609734964408252922573868075905425750015]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 11431576025277396528739037357693843026560230638332459769932839789954788018950529490478828509290642974486549969106605357848098692067972015875338338588088091130598111522003913586872727231996091579576462294860586849139052604469104614862688425714161208340569812431846980804315253950814856625173951732505121069874126134006721954980491794951109716441914847928082025707704228398115833844264776691415076542901535703327063314953914912661147938657307361829792514669345410212088594175641037610630459398357298607430462308590757179062154728111054445779902546686792536324679317376659169610824081480675466416610700470803567816018277205220790356302011763796341316258921499306823040810902069563341161049714214219902362647435206780495806079094862166062598735658933471338248749202767027330577839386659299190689265247343224706022665812053123243607503415340926492391387275545930783409600818663216338506252281401694423929424240651789708462178475448459829746609368497995915895505362775375348852656337452954687529622577523617047214470479273779912843873064623282538969100479388554701764035295663963340872036131634586812416726404271197766536034223940643049214421357582262837742534314125209463353568000424267974069295763584994315391200124679914865403399277307523971170524142456151670372115228892194880880929471323665844988892102697928308489860314574953068891489382907671156874324016751821815474764500729929787014385239012163654055433603929290903686534146314665052740286297135881496900406121457448855778896844355281631773440758279203349159397772484630551990295024033705848658542522104066814767796214509192263381403206249002113264135450628494971058202204855695734664347420562394141916620077927135988394562039983409207125531086222293732269027997168192231985458886751495328312504577111712238445484635566957481023707162212614354966416309039121616885476476092775222032099860009210759884387714521885943446919966277789363410866853867153121806026808362686334363977935186078472598533524245317108710521996949184545991724785117478515028726081680638047395281689789303286473481360591027151571535590817632908405266831751600490396991388665657029571611288818429749941944871702904350472708045090708641186912002662006587386254209186729465726374498691524223413011265339353722152769364574404384297126348571800463577152348293982033514898306501432194086437403157819906842401730909856321973140099722562908287808296540325251879864820953964087094322047715322744005022802735447403653905005139234861391470548709279092292875054003262469835866269098610810617002644926379780694351928528990300822651885634819033464005442549491498868794603486368761439010611336585420322520618090130640360142402025673055931631189193983113915844082195916786105763635607002497157812026642081125307815266348086853182917071525906359133079070133008364286943954109754254762472316116564788936637418459936939103085)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [769334106507357284087256310240853896862663061925673201,93912854798261387217682655052794180650159278274823,2270467642022338173550485915960409538214154,93911471977828522413824303608983256939786585127182,71512568437616099454055405333367002060796417502821298467420436,797427327635666638022579921619412357108527134431579117215712976739706492317602837995706440271304430532891,51628966284663177819186726883874084902798378739578883487447517,51628377710591224430730248310380476788794347643548294395607534,51628377710592321761220265279705630125326498916230813094656497,34131089994463431631518549411455436950477054044265658046078857886606403541065100874027132686830248511472126713593378621405695]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 234489701112243153388210912372506615424538742586672198297624402708536622922165905427789980032280452298053190190367973124606212901399986927505308576062002983129601403998943935671835938024685237575646178357834445137446936895590674703520086943036279280276358260726795578312484835740855310285444309075557426206639995537399557115729532284987434065316523680904310055035124473587406106002945323264360885469418274884562077652961835896985156627907934804781670901203344663826529976133826596667199470294550998834102056651997281943064659795098817480422414885651887173956147497954158096546679541696386487711639702206782748325775310344937860706889872344368258132425303009192459169529590321255186312394534413210370802961950424927831614536896917766107960925089881569105346953255144374793322280698379544061333829734160365491339209385432247523574749201541572710183241667406921623797542357692218590082378108086613047032518847644097928631145394326001406221490709010121428948779124254377006417828833475229682636904980374230122267588536013958350315768850395845217727625361482052141470231840850223259604210553959671432030529708138430181428747248696012146950356443171764947689344330718271409772902918866390152878119707171417311218693248260814520776560817094929045919492123226810837330942861207637669155061503974145468657226462832846260980355428932882715388583833312277737824114082989108405705732187226566561800704297458171535722632022726389288202606720980217117664260983576919484427488986630821476708966107855216470835608260734721991967748074816798868010331432579726022621946927991579335095392699014294467501646491083666829158162020955617383642559342444045756442339464064061078616680181494759917003818057828436994433976024199770856714516043292887220664340751037825626986437080770457332021947766363491407653600466589575756649538648974030176034221974918905707409729594146888179852818667608638744091580592466703251829794450231853794005620434699539169284841190125072347212120045454786805823147257238788842795308784754983966141395409972906136401492017232173592931697316044118696060106041004561627249913958798668077215338734780211423041707344404296177863655581996513988163512007741522756219343865503822128220363614715182343893612283973422206904888886563657107812239562437455185402065981951653396313577421019074140906570217264298921528781777558488924528757828016347243908115635721526642566658131728654200207702231026871236202390251318588099273543890731524299888963276435714139627270524667280997589103041008734318402432710732498266283216037940538436652013368002508298276988875186141077133376267048573621649334569425536959001936392821592028201570305736800497328593161188899156081830509699069894029749773436725296424881080798916301353007980944668069263747944165055078644840116605254010849416828455571323156230561648291330027424054)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11463933421365796809591390581805876420140743287,11330134397353536242894948061447794802759187364,11463802731668520802468787061463300205603339173,2831163650771634445813858432532703944343439041290125940215289100505564760949701553,46773717415497865997893809079955547256299849759666,11463960643955150484668467651774470961597660083,232516856266315336169847969965155061480388353242103195835904426092885474950112,51629113488055143250208710271638560023103221085590348614220799]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 845907419494378342017071991275648479914189989278080209544483923224444812774690363717231934163841528991142073199840737417167362247588006119901104455000846923299951652523206114497008544179396224269028591435504925391988486767120318576229133947995279286139110725673753313595000515978952902697289485488084350912423907610210199526805438408846275431398068261979984347099751866225265511933292428362684576399616490876039536090559577616468612145260175621951478967991293674171071070739522836621479971427656315575736165868815915595303207079062302990849450596012033830542823342367983907328241965514248739480825481364076442479722005176727249677621608029272326877582612700823481090589810884963579866913899220892838781125611634418016684120383720306511954343454434801871400784867332410468825632082477571084289359597541941725143732538586543982683850459446081642440648091324752684256397635586428955147189482859807214960356457227406516354980742749527190022055568761522921876896409421194309346896552646875082629333623801016598984503771268703754051137337965000989125157327457110648777323395372601363770275629967300970016761713294885105504599063928091212549561576460627550990079359233210238762568119776113737495784171467861441486722095608173888873040673907694011852992936191888286825236205692378320846999654998455555111271371924990696948468201789002525453590044650542482898037496140038221612221729313387971855675382799225479362618528738616091437854988888722010143766258908012947398548036617851220035043481480104860410260205319327164018207523879708226883101319231083671206159642809791214551229040562234366542480700772600865205885334555237088765815775737623601604700939116042361338509519317479844833360250917129413222671710536440989321399676031487593672686082239273127478852246969124852156562545215900424666307500675050938033376097331315294875679725032136188566566648476614450715647949770772481466779546236571684685513254049723191728081554928408834469480324840209782192075066976462969173640011575213254785232049320214842274822082649408082508016610634617481473842345965642119126629715689185857211861089507426423203738389832896979800791649842162886981689914855913968061878268146368377885702255719970044853014328383925307752646534591386024677500464140380547652459216518354801040086990322031108353713901250289124950617341508556650553663321464387717175182734872805583780363056247869386696577308831001958729695617586182554373853655691402393427417548277226041541194240380959185024815456227136609364506541390460417205066260926194331237005505569822390183210418028985133690707784148567935444898242751631226773105201936129427136931725122885590475331994809335403622316711562663019339204349289902843795303298698032346487617952178205670394760948160356970148068821743800444202873738455387398681680507413389574472018101237314413010108580)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93911471977828522413972913233506280480505819184136,93911471977828522413972913238081181097176844876954,93911471977828522414230422902501017655228305915236,93911471977828522413972913233506172365525044051380,93911471977829189218758263115760724471659163958750,15603927260779643078262842061569088119070185302532403269579785617456151800276629470719]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 19068357804153555018010856462108571212886620932034302552156729176783509860648909813587023678003059608039515002640106577548667661039711676710420127329733252771909298827049690517853722214687560921932676392560901861338695319167677286844063923083700298876180010598705296206007812939861108257461717054284263899313486272877543636604278030758334160670609619439807547145306354962226748444287464795938369433829031921648401542827173236392959054152770016032154652112961776304436717771412675298348662944540172908794692698806894083957751040379276266920956977683754303300499854909578073104356933822652254197598513390224127793721344627374262959376194103337337754684612373786318136938295123601345526309863518503193782957647103427564167406827764365805363907942180274184882886324314921502188818989482386479824888371256109753209658182367534548461266263519854271580829528653218630525917286779825140547589447636849735316170723644822901426905826139035260843627025655349722397623445954715939440016637356288783401277514284698744161351317875492412389979485764936919900707282101017664926712921814748335622199170132274382950672377749904935917701333968777514343924964646138960130631957645429329568618604552103393948241009549752912097620727766490615970575689206015477093176840304085520312955840297171445665358465114485862349799139907562155764325075150441302167001158231826353196181269513296722140748170845913910164449856968950776943770659680396507343423069836462688577778928062012183500245971067076034801844151403553690762074044801206436829808485850166878950391445921145455996509373955683009003295443368417818004450187249500836371933488460627857992024660132646309854334908207932283221729243364883927433269951545373247619468865080376316030902455648659762625157262936878217473763811992476933245020439513992945171350147437365083545535929286031796079287621073249595907702123808763572377498967259116101162315841338791229756791703934575506305695459570852377272861886548412004053957811646143937339379204893881613273402417133228621414820840741913941765275595919107433206601024504878825257936421874217494719525147565182012881719365790409161971039486421411039320673370592261662287641594368451186257459299113263814759169087531406361839390942756153757217134432110249748419124559350400226894222173172743478312485761336380211085284506604658568807884399618400381727407829960619179853258767540145862587727712518933049783759951879659151610260743643360043002064544030902963782969845057096837004446580128947739686704481424120072105675784414869415113157017341352591606712493987721736032523168776452635692021881433048302117231477520832007791379509892843880502325499874736113069142229185462116302473794514380665830371589074942926061413482471079306097144490237832107239851005857765841088219221389004)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1399389981893129980770115608088780689260052]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 21 s23 15872 (Replay.Compact.unpack 21 15872 4664499314938863866456077091810268924492944060224211709244434738241982698032837485113580411723221400785233398004)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520595442829027730227936344570042651770880 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 15892
  rw [show get s24 15892 = 231584178501592337520581971511847782520595442829027730227936344570042651770880 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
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
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520595442829027730227936344570042651770880 : Nat).testBit i → i=28 ∨ i=40 ∨ i=53 ∨ i=65 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520595442829027730227936344570042651770880 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520595442829027730227936344570042651770880 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520595442829027730227936344570042651770880 : Nat).testBit i.val → i.val=28 ∨ i.val=40 ∨ i.val=53 ∨ i.val=65 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
