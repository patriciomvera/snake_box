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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 39034206347267) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217805837) (leaf 95117487743109))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 97316511015049) (leaf 114908697059465))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114909770817679) (.fork (leaf 114908697043081) (leaf 97317584773261))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 29139004497941)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (.fork (leaf 46732801187861) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015)))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 101715094462613)) (.fork (leaf 119307817394327) (leaf 101715094462601))) (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 119307817394325) (leaf 101715094446217))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 17044376608787))) (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663780156267462668))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 18144022454295) (leaf 34636831121435))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122606352326811) (leaf 122608365609119)) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140077751713934) (leaf 1318945))))) (.fork (.fork (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 1335331))) (.fork (.fork (leaf 23641983311875) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (leaf 55528894275619)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 125905692565667))))) (.fork (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 56628003266595))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100616656707747) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467)))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 101716705222823) (leaf 97318121824393)) (.fork (leaf 101716168335497) (leaf 128105521160359))))) (.fork (.fork (.fork (leaf 128104447402121) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438747488291) (leaf 58827831894059))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 103915728511147) (leaf 97318390292621)) (.fork (leaf 103915460059301) (leaf 103915460059277)))) (.fork (.fork (.fork (leaf 130304812884139) (leaf 103915728511117)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61026184060971) (leaf 61026184060967))) (.fork (.fork (leaf 34637770743847) (leaf 61026049777679)) (.fork (leaf 97318524510375) (leaf 131403384971431)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 26941189365777) (leaf 97318524526761)) (.fork (leaf 132503030849709) (leaf 97318524493969))))) (.fork (.fork (.fork (leaf 132503030849705) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030800529) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323)))) (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (leaf 133602810945683))) (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 31339638579221))) (.fork (.fork (leaf 31339638464533) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 9002857885867424759972) (leaf 9002839869819446395028))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 101717107859607) (leaf 105015642841255)) (.fork (leaf 105015642742935) (leaf 7010591510958326464662)))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524279136309) (leaf 66524279119897))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 105016045559979)) (.fork (leaf 105016045559963) (leaf 103916399583387))))) (.fork (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 33538661785629) (leaf 68723570810925))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570810909) (.fork (leaf 103916399665325) (leaf 139100906021037))) (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697948)) (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)))) (.fork (.fork (leaf 1564735) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))))) (.fork (.fork (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (leaf 5839069255))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 48933166964805))) (.fork (.fork (leaf 57729259987013) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 44535388921925) (leaf 51132458688581)) (.fork (leaf 59929625469003) (leaf 114912724082885))))) (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 114912724082829) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 1712209) (leaf 101553901283135817486237712)) (.fork (leaf 132505178579145) (leaf 132505178579089))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 8265082710607389065360) (leaf 1728595))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981))))) (.fork (.fork (.fork (leaf 48933972369477) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237843) (leaf 121510599237829)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48934106488855) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526963769431) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 139103053766869))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 1859683))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 63229100089443))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 57731139018789)))) (.fork (.fork (.fork (leaf 59930162274341) (leaf 107598678076773038304280612)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 128108474425509) (leaf 125909316706469)) (.fork (leaf 134705812644005) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 108203214782563847118798886)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66527500738633))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659625)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 9150634525732254580904) (leaf 59930564976683)) (.fork (leaf 109412288176133265261609002) (leaf 130307900334283)))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 139104127639725) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826438324327)) (.fork (leaf 69826438324271) (leaf 69826438291503))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 140203773485287) (.fork (leaf 9372022478413690945710) (leaf 141303419363565))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 141303419363505) (leaf 141303419347153))))) (.fork (.fork (.fork (leaf 141303419347121) (.fork (leaf 8892402629997261095088) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (leaf 134706483601589) (.fork (leaf 9298276040562678857908) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975260727) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 141304224719069) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 141304358887647))) (.fork (.fork (leaf 9408965512754617893054) (leaf 2105473)) (.fork (leaf 70927023841401) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70926889590881) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304224751857) (leaf 9482770506747171700960))))) (.fork (.fork (.fork (leaf 9482770506747171569856) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3457297))) (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3326231) (leaf 3408153)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))))) (.fork (.fork (.fork (leaf 3440927) (.fork (leaf 3522847) (leaf 3391779))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359031) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (leaf 3244351) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3195219))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424599) (.fork (leaf 3178841) (leaf 3359067))) (.fork (.fork (leaf 3539291) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3375457)))) (.fork (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3506533))))) (.fork (.fork (.fork (leaf 3539301) (.fork (leaf 3359079) (leaf 3424615))) (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3391851) (leaf 3457387)))) (.fork (.fork (.fork (leaf 3539307) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3539315)) (.fork (leaf 3252619) (leaf 3375481))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 11275395112) (leaf 11678048302)) (.fork (leaf 12483354682) (leaf 12885426183))) (.fork (.fork (leaf 12886007872) (leaf 15033491552)) (.fork (leaf 16107233392) (leaf 17046757502))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12483387450) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 105562780467216)) (.fork (leaf 105563317338136) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 105563719991326)) (.fork (leaf 105564391079976) (leaf 105564659515436))) (.fork (.fork (leaf 105564793733166) (leaf 105565599039546)) (.fork (leaf 131953878499386) (leaf 139650460008506))))) (.fork (.fork (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 123159530176596) (leaf 136353669906516))) (.fork (.fork (leaf 136354475212896) (leaf 138553766936676)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)),⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.upC 7 1 [5, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [24, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 16 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 30 2 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 40 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 44 5 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 50 0 (by decide)),(m.bitC 50 2 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 52 5 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81369497767946,310099059052555,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,59379265671190,332092513292311,340888606314520,464033908625433,340889143185434,464034445496347,393666775060508,464035519238173,94567933251614,367281180872735,376077273894944,376077810765857,499223113076770,499224186818595,23356280868,57720213542,62015180839,62015639592,62013018153,195732667797547,230917039886380,195734815412269,230919187501102,230921334984751,459649822396464,512426380529713,442056560644146,477244156055603,459649820430388,512430675628085,477242006474806,512426378563639,398961164933269543421546553,58794086458,63089053755,55033827388,63089512509,63086891070,34536232497912903700544,178141555494977,204529834561602,239718501879875,459650896138308,486040249208901,459650894303302,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,21745864781,25503961167,29798928465,408630210234900743977504850,32174977212080062009427,208931102888020,195736424386645,477245766996054,490440443531351,543217001664600,477245765029977,490439906529370,472846644777051,490439904563292,543216462696541,208932176760926,204533591281759,208931637792864,490441517404257,486042933760098,486042931925091,490440980271204,490440978436197,481642737930342,34536448719079703908455,244119770468456,525629111111786,543221297156203,512434432610412,525628574109805,543222907768942,525628572143727,239722258862192,521231601340529,521231599505522,525629647851635,552019000922228,525629646016629,516831405510774,552017925083255,31947657336,33021399161,31409672314,33021464700,31947067517,31946543230,31945494655,33020809344,33020285057,33019236482,26576785539,22281818244,3664450022650534889795930886277,66311590022,67385331847,65774129288,65773605001,65772556426,67385397387,66311000204,66310475917,66309427342,67384742031,67384217744,67383169169,60941766802,60940718227,56645750932,302267762492004626020765845,274910391472278,266113224183959,266113223659672,266113222611097,274909317206170,274909316681883,274909315633308,257312835670173,257312834621598,257308539654303,556419732115616,547622564827297,547622564303010,556418657849507,556418657325220,538822176313509,538822175264934,538817880297639,279308438048936,266113761120425,266113760596138,266113759547563,279307900129452,547623101239471,547623100190896,560817240772785,560817239724210,543220758712499,543216463745204,279309511921845,274910928015542,274910927491255,274910926442680,279308974526649,279308974002362,279308972953787,556420268658876,556420268134589,556420267086014,560818315169983,560818314645696,560818313597121,552017925607618,552013630640323,3723878398533908715133967536325,295012731564574974149791943,3367337155829698736959615799496,33588581533914097254983533853282508,311907879299243541086212302,23909610725211147210959,6174249168,36780085458,38390698196,40538181846,44833149144,37853958362,38390829276,41612054750,45907022048,120960507810017,129756600832226,116561923903715,116561923379428,402469848453349,398071264022758,411266478346471,402469311058152,402469310533865,411265404080362,411265403556075,391704363136410020340699372,31289353326164871090413,33650536567599693697262,33650680691583862575343,394124871286943072905269488,33945864629959086248177,191337842970866,200133935993075,186939257491700,472847183614197,481643276636406,468448598135031,481643813507320,472846644646137,481642737668346,226526510551291,235322603573500,222127925072125,235323140444414,508035851194623,516831944216832,503637265715457,516832481087746,516831405248771,2525699939344351588937154498820,101210296582,110874169607,3050428136091370625695794991368,2476177510334501902959153615113,2079954478262363281442927644938,2079965361398734984301899256075,111947714828,110337102093,111947911438,110876397839,295012141304800008190693648,114094936337,461828554846755158853521686,473913975381508598435877143,494455678061052546466844953,2297839181240535331792960917786,295012731600610359648588060,2139382855178826834701491671325,113021456670,116241895711,301056917940763964056211745,24989077512599129068293972283920674,85080409585215455019622469322819801385,291385511383846930658562347,36750364204313750999341,295010370147117758516138287,85080409585223917500413821525277937968,278084965896596592349352242,33650536567599694778675,291386101679666085457367349,85080896402689045516132031130746425660,2416750342639168027681126224190,113023684928,102284235073,110874038594,2436495720376259463441191375171,297423793991242605182685508,308311653576219430940381510,28042366043830084112712,229723062631056051436032329,478750269027835068952154444,3723878398533872666537954611533,102285480271,3819501137640591697,112486027602,3773396000105323967912179667284,301050571450086497807700312,308304126367774272855937369,162185370026511246986551563982979010906,113022505307,3783299521305122794240196153692,308303240906006947791933791,470287788290532664729211233,470277161668759962972721507,67797605706495997883648211980384342375,301055294375075096216506730,302266286590364541470970220,27009186215327559356781,302266581756288517379789166,105505788271,3723877189608053071708579172721,461828407236833154376339828,3763492480381354750471275680119,10304702164991478401066422056653178,111948763515,301056475002715806500065662,3050424501049752422387882791299,37192671763905632932229,111950074246,4129922732009881355041239863687,102284038536,3773381483992414502928971338121,25151356591633120091278263918104971,284130628156466261864092044,37634727005355653271951,295012731672674566863458704,3723878399419406515654096589201,101211345298,302259054529800367040696725,297430878405763610013012374,3050428136091370625695795515799,2436495720376259463441191571864,2466273982050450724810612576665,36749283289814641971612,302259202175839138057359774,308303240906033336071000479,295011697718145550341771680,3763492480381408740881655828897,302266581756288516842918306,3050406367162458202950262493604,3733781915305984538622387294629,33650104160455031427495,3723878398533908730519077163435,2357267558304590876233798455724,308312391481982579375968685,301058836456188620449812911,24989077542822864908519858592584112,70456386216624323759461067773664432564,23041728506159402222755218484400565,111946928566,372358007887384040822149560,115170382265,2436495720376259463445487063482,297423351269384840449135036,461828554846790351815905726,3367340786149004507199608328639,30992789678531565930422283925426624,3783298311641415349487571767745,30830520495764186554687255288385987,116242420164,30506011840789780536677421177147846,479948568225676996370371016,301058541254246842370396619,297423793991242607867564493,479958604479581744309408207,70457359891139638563532955323616924114,115168022995,24339961175909507221069350174233044,116242682325,3773381483992360453135567294934,2832560357779561272978568679898,308312981777792938081489373,302259497341767518455140830,3733780710070000138491606798815,115168154080,3119720129029576518541408604642,37635771961429442105828,1257898213499594034883698889191,3723877189608053071699988222440,30830530399284500837703066202313193,3723878398533908688737902825963,116242878956,25475914766626949163759140548284909,3109858921414614335080339771886,3109858930269051490465220039152,459410555597551108461859314,3763492480676610742045980365299,3060299007143878265344639767029,84566512119,3783299521305122741453168022010,102283252219,3773352469772257303686535320060,115169989117,3773381488715303467134850044415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 105320919287572141157952083157297446304084823837324656364891265880238692560669745464723915190783177778919277525677722407009761839089813450631337466132788043038275058339060899099953562026118390961712501485994501893092249450361946458122360632414993287523975064714879725473347396077676423208514227733504970560310577474937498460327242691795347884011382405791628907785506767326733920954765341710380342898535087469891647601715325314232573095271762778140907155339378807205743001283410873061706865229089997106420855510240039884875433820249751825900944454723841633548936728752009944076155041741658809654824646385463897235808845754812813264869995214145373041374287971420339195389647970414519611971594815000932150098109202372041850070824996196116832229914253385709781782068570539895842317760659456546214403476766898351551292958289277540364096952786393508226407460619919790724876683456694457653384881993230529735433287135527502915009147020553898653371091800389054167372131287340852278404702718405230597872922454604653062562986512110102079580675630276576802860014522368655213748314410834332295402338375089440780036474705180307072838011625326931061764980138985833446136348451373177141396571761486397364523738191153083449411288573182531080102883737502323269649215109187607152032081832927595942375979812953469340031336402439018089657189805758168659748510818141994754264042917385876685645089919011892837455269876464955049192711229248630769496576808754241295246005422356841934529372448598877069551473916171656740443680622981715804237676452314869842230143214771308921082977519803779662079109309998314841236282158738553405268066544862727716287974977625655623241603254224362988806587807201492692566411889953421138351972704360174003836338937639501625565192556638217007268545982501035061934197676696939436271319181509560120310881829097714110769435617057416256823277714196515264419391153655669690455552502440362594439564668509046947538394483073757427381597058038029173765692129987153752459823001243044339586191271249709325033633779774447105792339249317923718111498552930090363839594516486721028406590448398187276678368223162520228526971649554271001821203013768328814100902253391222099719331244486525773090216097382765888601527152600374786813133959478199986398395234142953777066764864677902539098007281947667942195685422404723624800711212997835449564715660973267863063610514999600047316938775245957594811519965065506718818666970150407224974040698134329863933610874238196052474195442308943860538969215687544900862942344199411236358058567360684659617881184417218977281517817141567685687356244230933220039105763391866763375785571468793292079098660480719078003655832201840450293646347361511450013813224356351492712140455916635005468532945220198792861946383621340441169289436278610177065322546433739583131264184179636805234073111129188127866947241421796954193517633401711475967437735567663433346767626518095789220360890258779227619185626982535153196432374032278601356542272683418559045269975410742131125733511744357373733807949727919711648484925326720473424082742517682987376556698042374216744476014153407763540554612935734894995017538598140377693575983735790746408795662386617700731708913198093392005579869176144111073901421946053821711467998769023038171204398895381483970445127063326722445023953332005568303335133833529244836689595185037593473744740653528308526773982296956071091327871241590683909786844272893665158294592031532328973677054052276137098523209296800329421741112978230890340361380504627616683679418593801957341939690780205471734577922541557412355729813543247058516902186150688700093608321264639765472733935643714283914075268869426038270636627547855056220071861668920450594520060834788294677118355587020075562025873674671617271323245576524536571818976699524576610284911123772335408192159112840048114431721127523974913221712704501020978449645477153046648570719046656265194595059604330891231099510191149332277275892226403451034226511716887971633283876937020712515598502288533218542023929916574727157113424795484935132314554576095723803481185528818181091219835209407090022777395605076552594714116607200081401663380717153750420290232865439247696509831827068940407988235192362130618814603119503003174900040534350927563147243134721637044626535162232338708297639204849066688554148801600389662315666673872972680392184782448540006077127449119059853226130525328235616437443345320399394568010059816187445543740376066)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3119749143249625618192473395714,379621450313938518376616451,23041728506161468258095874416710151,85080734083956028483959120700346536458,301050571432061101766021643,3763492480381408725488492253708,3763492480381300654490599133710,111947452943,2476177510334501825987165655568,114094019089,110873252370,253900692985116129179111956,305885979634683029876970007,28558900526089675536221329599468056,241814238730091270764696089,2416716485041508486718147039770,249922448552422044946299815446302036510,1822468994867658184605565194783,2466199027616526871086307971619,116241764900,36749283289818937463335,305895129976429694563029545,163514598081719703039442622885966909996,3819512132756869679,34831632655246777520689,3050424501049698372594478256691,111949287988,3733767407458171298338078069305,691534197289090745499707799550777822417474,680645824944624516937202231289189549871691,301057360662648111433388620,696981372074324490308988527741520248083026,489630011036498777707057749,3723878399124258614864468775512,32470161148251430589026,232141207274246138462376547,454574999821002989960434277,3783299521304906568672933286502,116241961575,114096771688,2436495720376259463439580762729,28337117550869238256235,20284846164662158320711406885868144,166172485690399667443894345174160052851,15578703124155107335238112896848504,288967363785980987213877882,4540129834176254588,32321614270791040504446,256314707179050564649095807,2436488466673677744489534001792,34240472037204135481986,3793203037191682791817545257605,3773395996563116707419159270022,32026394321216353145480,470287197922664710911758986,459410703171527897864082060,33060384698677232177806,374785156793719442012574352,2466254643221995685269370573457,2515764992124333326563903804051,2515783127635229254868411617940,301058983453634264909746837,278084522940520851268702870,2218658173032152683010557219479,2387030109256474025168583266968,2466258271770738362762127217305,2515764992124405432545580159642,2218641246004390540363750707867,2278072040624667082946726859420,2387030107042468368978693591711,2466254643222374073399976661665,3763492480381408751883483222691,32173968282603196322468,32174472685761461818021,34535655966782998516390,33945143970446965805735,34535439789602838221480,34535655962384952005289,31583672463447323906730,29517529023204852634283,30107896891158669955756,30108185147923906335405,36750039967126250623662,406215605132538870822867631,442483380261475680100225712,336094070185619924984599217,336094070185633119124132530,423138205676134613663027891,253902021312832249476518580,372364058473490014717514421,454574999821002981101966006,379621450313938522672108215,297422908529495076428681912,279289906697023172663087801,19554540751508868847492566442054341,3723878398533908715125376586439,3763491271455481050856539722440,2476177509596668168808595821258,35049271596843900279592537636475595,696981374102595161235098419262847787504332,454574852247050402700890830,493256788495342665231176399,493257378863210619048628944,4278468278593876283036271448785,4278468280955347790035913347794,4278468282136083506145896501971,4090301392622498481251604566741,4090296559280619463344416559831,4090301396164705704361229619929,4209143638755366494641562391259,4129886453165805148516367045341,4129915476241102157048018440927,113023029984,4169524719433412293938318611170,4169524721794883800937960510180,475112864947218479671546598,475123491568991181428036328,475121130313705348586345194,106578023147,106579530476,484794307758040261008233198,109799248623,282920816586847326348251888,282920816586847324200768241,282920816586847320442671858,282920816586847328495735539,282920816586847322590155508,282920816586847323127026421,282920816586847330643219190,2317687329479453365614562579192,34536232493511633539833,30255578934535570723578,34682797512225863111419,28337333750042583896830,28337045488880106607361,28337333719256258319108,20284796639806441709977091107197704,2505885652097600298778958631689,1901686277344567759719668060943,305893801810869576514278161,291385954105665107338072850,3819512132756706068,2525695107773648276458404778777,2416739461273719756116578145050,4576066273292423964,2317670402747001198388252250909,20447046011897116604632826269274911,308312981777792936201655072,34240327906621554660130,30831778316589461103425851427263269,162185370066125326029605977209815700265,2387034944959824541282809680683,232141208373131048906036015,155537688445777277531608459808732091185,302267467019820483630142259,302267467019816075650634549,664272391165903886098524722651838063973175,27156778182317086839609,268409573888093161519682363,156867889997223168684656616128699700029,2476164203885642158507327034174,155536227854754387459920287258294358847,3724005336778040008708385936193,2436525944407211570107343934274,264782796933714012697236292,308303831273901288814613317,34978161647371867460422,2416739461273719729718365950791,167503012097160015910174668602534073160,295012731564508993519981385,2436488466673677744489534296908,411048357058066173695497039,308312391481967185406956368,297428516934256593191146322,277154422952952319775224271699651990358,277153449070441320806481346283101098841,30845766654107052020570,10304702164988673919436088834691935,3842681951956134581177951196000,460619480228118677377422177,24989077562165678022353925388538725,10385831797359241744817104956592999,2218658173474874540779586458473,28337567983399742739307,163513705180270131314024230653755331436,17769470778161000238398614088029038,3921925832277013384419533460336,32173968282603196486513,82955899762,3060299007143878265346250642291,34535493832798366831476,36306615475246240863094,82955768695,299847992103104139846980472,10304672454427731070294098092790649,305890702469599640033039226,3109858921414632362678089487228,2292346735076584550212145894468149568476030,3050424501049698372588841571200,22717170333585195676965467746669441,2069121502376488532258625379062502541661060,2307797108824925572868450816902,4107742508908417927,2297837972314715717163786212232,2218658173031756291474678879113,17363723556929452935472018985325450,2139382855178700727314318660491,696982703249649489134464017534816590238604,37045314008291889779598,1901697158710340292683254207375,28337495925805704811409,2238421686427551918456736682898,291386101481450518387626900,2297896001934901052658784932759,256320609110236663533704088,295012731672674566862410649,32911838036754411623322,2337507670653596706381431477148,85080409585200949090504828480282989477,265995560126495510560412582,2387034943336042406934912078762,1388516896887678726222996641882120607732654,1312271051200812583571164243902809201709999,1350403942564537833399225782042702287705008,276876482852898336196400049,144902403888464179111295630985744356276,15578742729772703643040896451089335,1350403944430539332438731522341208832807866,36455018197933184127932,1285060426603059688528929517060357298852798,298634195694498312483771328,34831632655242214118338,2436495720228595419067758449604,1344952781555640321785227748073507641103309,1339506269842911637459223167849955852293070,18661936420845493193325855960470479,24989077512599129068293971209982932,1372184672503439754331684607323863545418711,20447154954256206821151155791467482,286547741313379242513241058,11240887867063642683024573263847597223783633892,34978918342278345528294,1372184672503469469728330842999769879417831,19554590224376052361844830953804782,46053574532403701463813402901718765669302801709984606382464700241036907519]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1583635208487484214962045485813443849377022191575425920906536287105436035534106226352616165332543010245824825304705765728676756945376833227014946314920075615646079097062325945001232776134350865948729556412103691371203746228400548559231763501340132133642237599230836535087155625049426905050957700542850763261142944396338400902523825978299818250651507793249669391761490048957786243774570350803292499504215386639224350892391747925020453295824486471617621636519908457396582570711912029167017759995653546717661799113362938082177974691432935583189150885181701753693260100322929801820554239048551045828789161179003439282250637841519005715238212952413156068594908514951384827881199725004163839050687144899797864202738413543498764445267945846406329920833557882989921050267447111441654091304879837423996965973917783186942534983501708037295554076094749508195378204122473424524019454303237190769214919846884973332581869693050741246212099477721207174841695454948922821990572534401931972706253472340116862364296693104362926116437947714329449617266415622241911884112285495063085299839483636011278586519905873117828213506882934942368430569386161973005786516123241284270613123507489397123205236903346490629717793226917191193589712508372246046556087057869524575440274917897528343622097830158968318270574584870979004495499845503427075092779047645855249932254239497967607840931635950488170146540584263351945785113648124744372341457344155529464743507744170273670220897659140093471043914091559400189687554676840240266920340175682266314899447238736118026379019112735238989252288278859010141951023279100022514701979317617084293307544256635821744805129536307327819394363054692360118695240801268199130666405953590824701466425398441842603196505977358220267208829844744366136141082208056667757483485379768166057181963917478334401227473845904905305209100616373485003870634736758049368449604313477192372352385374962979893714240319614464579842059791100099377208403323356148565720705926882204826916304986209471543323715205439242412642534680101305499309341223029470803863477009544913521515015153180120462667290760086582018332427222248530023414811771977569950363744687621830730088337902559709338795132849394850657376474060047054711971797781807388894905142546114384665786245386557212241179657876656456523297193822016195426638549280374138016220712238480380655876630814974413340318120803104570724775007645854677618034209058221404935948505774845930760027761706604505242483948236597290218593659591387746653899973878694974830729693582093400416645014734879399621259210860238509587374783113016696057378774390876038338217408794330939544701249437302608572933971084841172515060299071544090388774555399811049434474986841821591937701282596516212432333077953019579894162244889407620188689919634954610931755276838912817252758214805368628082040310053862674789809177289057974773091613009661958359088919646127507238644600328537698396980412193946054699952699476181593228438883892438190394359707090729928695192768038835843580969154762759951000008295469958794605267360861983387775881262054989027706390205821254111030150642734146561716368937974382420779810896549172275785329342240292685428466831519607506730269675687161719877531088978886969501338505051483936583247358061628492833098222049711118655129926684918493400253452112834746451694154426102897133438996322734463702923175255410486686661786505043837825130027356848983048212726912331490930975060804462148939008458303672655943036036734227619998932734856881152469310005535545141730767517113750477948466488910805556812810228176436566592632338838037365988185502117956779590759051034586743834600983522628890468469444638091176394744618021197432470355966256009914565324277645238839304051115084190134125714583859231355660709192126850998216667801990118889236586558446255584413429839645556086617061052374305144905118000213537196434699617561604494657495440655832643493196805382843869205522661226498362730)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [28042438110221288936453,3549179592655148039,1361289658887129440048280389664088835232781,31879811277092125316111,2218658172441460481117046969360,37192905966481298560022,2218641245414040686809516610583,85080734133492979066594167933251490849,259947093583189105867265060,1328615239529489181629569740785372501120037,2436561009897618968197820126247,1361285005047542413680798311528592954102824,3050424501049752422387882267689,301058541308287839143498809,1361292982525234388692270779564035243086908,301050571432054504695731263,36602375944750834127937,20852842772501821809555395412169794,2436487257009826217531498337348,3892234614885201898028365321286,4143813095423579207,273244834714925284021343304,3050424501049698372593137062986,2218658173032098639815028773963,4050661917871631396599383659597,3050424501049698372587767829582,18243686561005654557808087485114705637470835795,3423140386208715861,37193104124837518546007,23041728536384761700718761183351896,305892768649057679571948634,455773889440793453876876381,261155133526676654541411423,222466703393909317098968161,31288920883831541240931,20365421138231644363140675460994149,270827720638989863851168871,4129890079943263992403891164264,34241282748907394602090,303470489268775985860318317,24339485792427016597706669793252463,34535439789602838320240,295009779797257610433041522,24339961197672090435516342991754358,3050435381382074904257051628663,36749337333015270102136,1901671769201714720458137408637,2545504569648414833844825363583,2387032521352242679496432882817,2416735833167915194939288622210,297423351251352848142472323,3050406367162404153156858975365,1355848464654430051048671358871071753245831,1339509593156626763700139776029846174438536,3050387024349290319090063021193,3050387024349290319090063152267,262368634679266714182947984,36306507388855183971474,2476167837747515523384649159827,301058097577487400984384661,23041778062448813709110373809427606,2436557382677474330519436203159,297423794045288006176937113,2476149696628070683185024570523,34979170576848733148320,166173459780896683008791194393155671201,31288416254140858668195,20203716511733504764893471371695268,2466258269556732706572237542566,2079966017986579111548333069612506427528364,302267762492004611255801005,301057360662648111432373422,256318840042486368486102192,34535601934582855079090,2387036154918913922263687664822,74445774203715786664649797383481398456,257528356446190115056555194,3723878398533872664338930373820,67797524626382444011397843746247808190,3367337155682124784364033807552,459410703171492704633394370,2505882025615091126907235734724,2387025270896468041701338911946,2476109802076023411421133739211,33060384707474399073485,4090301392622498481252409873615,34481304688683962324103680413308112,20284826335851861729320266833138919,924931777783629687219590047155542843048823326352020731,27585225980556892053241351174395132,32616690140372225660158,5709682301696517132684382637595283649372755204,37192960029470452225286,3050406367162404153155515979015,11062509097488693951017125307846814380531062033,33945143977044304172306,34535439789602838385939,3060255481682175350000681489684,304685908918776304995669271,2505875977444038076224491623704,307104350277216629134726428,307104351286161486278300957,4594082886394811678,29518339688731844580639,37635645810052944598304,2525689065948707464516047213858,2387032527107716926675613652261,1901671767873459075158502282537,37634745028553745962282,19960278086147424687383575307228459,291385954105702490733385006,459410703171527889005483313,259946208121428378947196212,279289021235282238562309429,264782796915679820830971190,411053227052551430178739513,1267801730861713414372449490234,2486073775323033812326495163707,164178806342241250217761168495342523708,2169124850849731419436969727293,3050430545678742395942117086526,132938378350957311183242123299696678209,10304672454429650288379272804373827,33831970449157917228006705197618500,1312287004208619690571254432823024769504581,10385792185693475230774514389128518,1263270388984785606976159265425265105311047,10385792185695245956060604315505993,10385831803401509677656611004126538,10142205168611741242949953351456075,19960169089388443691848181800867148,84415795567515960144007297550290392397,166172810535768285987940306368754324814,169496691514600756586147933799960253775,277154422972770233947747054236986676560,85080734004719403193737504735049454929,85080734083962073113039159651401110866,11107110617132178985172922802944878480742946131,1248192555934793988723529972610682611881254232887858516,1017711554404873293105251045721857102048736365873599829,305892915610443749014705494,23041728506159402204740819974919511,696982703573979861394791368157268372231518,9317956058758073430759218042018397655946250032988809205093,11107099728096437515142092565397331026569598313,305886274782577213576648043,2436534410725430145565474985324,2139417916241367092773257385326,2268180609716298340578940163440,280504588657422124186735985,305895277099960736231200115,1862074615858022673997233526133,305894244640800547561444727,232136190786685404796589432,156867889997223168684656622728185386362,4090296559280673508740310439293,307102431815925334666122624,1328615239042711351141929650579851876242819,2525695107773648283055474546052,308311653576219420471170438,1399410589795486789484453142734697555498377,37340209683300512241046,1842265156787323341012868404631,15578604088951669861494438846535065,285340734711847580704871834,23041778062448813961316353404704155,696981374102545613409348063619647491839389,232139142337794793436517790,276871169560024181851690399,18199259295180862886298241711057086235334219170,165508034357877941549763662685065450915,3367308141019678070733075486118,299841940201654579430593959,307095495515865831752832426,163512407106055497606972960848680129963,308312981777786339131889068,2307781386147956292213910672814,19554580372846190014905901355570608,291385954105731089848112563,10526997206099347379422238043349551516364051894,165507790582669788243555286333932967352,297422760703314519340651962,165508845664166816709109368794273289660,225993748123297664182642430146966754749,2297839181240535336186712069566,1355845140529606680952472286009100484777409,279289021235262444668556739,305885831898583260891944388,299847992103141523242325445,85080734143383198392956350007671035334,61151384419650298246720488980674385353,2525699947904559663630645040586,151133585647605209121985995,11106936363313404809832642146229663786092991948,3763488853161210035821708481997,279812878904908069673603906664735577550,44578565557707445897372854430992377337446679320015,20690444828251811549352871388517840,28558900518836120726630940724336083,84415795567515960144007345929339180500,461828554846766162560095702,3367314186239072009213235205591,17039707665120274088873382851348301961787217368,494463352555136346871109081,3486193907448908450652113343963,1377607923699847395715645959524531767875038,301050571432061099081242079,285334240503053958723573216,85080409377227021309897257387905947110,3723878398533872686337485444584,10304424822893084197823454422930924,3050387024349236269293706843630,34683914569881133913583,3783299521305122741461758973425,11285511104951098538181693921800250080659150325,19148912316906225125729595191334393,1339494970269310793653317756845070382798332,504140809734245323371353597,37339579100177643247102,85080409377227021162323304798229534207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 111191485755386787086802246721981144107979105231323583660871180570565998932581523988531397038244680901098286318917361340101247243237086451845388500510263286934511049524642825802931372669045139003763967425101951861583227329959024791078723978614941488363379445354878147396782774889538785257778618384704613190209427991606103424727064609880072797550033343451447960213158384626813603214986830100159467070745323450728037101523076701382521127616103961972839344339441986778559579968700100536970170871848987922005015339972365719853442950672822493403310342365099625703661030479974000484787969953001044350875569531194307514743985542492769033927104448719411221190896069505298153975759663071568525039419462316549566257478809936866093708558211215080032889791036753552755649263116301068940836192711339228832644270577369096975157123407752116464024678740306003096989233157582800829749166674443199405966995506782524686759098800370605536129721635222197952719476443204094084521869355445423004105229389811023497495756931459840145697182895585599682421015069561872494234518492166177820337556113559218003276500455064270287002903596587373242398014365191143077106016109450914310152946313222675269727741979509894904435517991556896714736350307532441582825188071417214261618990818306376371966295977208559836531422162492509201048814078653848403782440500121035914119101747756231239230853805228268978812521620300805520269694349494928250388619055304683732020188245475218316288609071270843932306643152800664518548085102263915587058693140537520747081255897369020997481807005102308316397164184385185838096656524829365882436492397630893756774105141094645628170566617499263508840896211718099818495949470880579954331013758072018048950145459430176904573540483766723541551621450756228474821818137873230930865560587182975124416235865056869548903544610001301819215740937635871975408602424664487075650720361523813036035180279852571542226733363082762443051065532433039845382805557988864937422631119461680667688619998862443856531613297511717613770449029245177882174533502327760183699349855951089940954509441043643038973178454546628123474118425620285118250244065638301992904871861502462484910267726735579416860257131162027483111300514871994472959250598558031679256383841483745368592181190696014767400823796206344763918878348480572939722414499165978775380331876616596163861234962487892189895404307810744491045194644412719900235394217848474575711417942236025813515754839410328365609990660796771949734914624185904112415263411575615180445780512735334502705277968972890101644816698338917004042364932021013214447848347679092672248072810145887139013442175887416453003765478953703186073522273372322284189618065356847042869231192663830454393368092167439784133465568211201173443401075956126771668404185680481590304612323834269711546290682640720897925113169989801802336428178528335168843056772636574583988902844381741285648951818056495511823964559052673151260988395512043739497265838922788511978814728822436816159385619200935866246039140810233335929985894804634450026933356284271067890080268033408919175732925575672976445876045420259334676153002154450518845099961357901764540464482499638089844806956502226594266261144936344398041029979988348325502781091582711051546238934992223008193393831829555144397167682745745146436103657643131648167922462423483495384523717685914409503615301050308597937954919174408051394111646343702292309328363253237924933547251172301248745742416169214908100484499314109707067624560405756378800967096806299552734242283939722461241015797646659388011560826280514443733498892495218093304638361825855318439975959281000290396885045968574515672605986102292568666078850170421954069739050872447393147402672826418264599578069854518059207656594614692728716580268758465605808248399624054913033778793037429141948818340009957161855559739918197557159398606745126424)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1045415228786829455761797949068030960080388,3892315606715947087957032310277,3852701525458814919160260335110,4040868417629307667988055332359,3922026173857911161597739406856,3852701531657929866203388450313,3892315612915062035000160425482,3931929687973079256753804285452,32129238419872409224308235301197325,10225384981258663176892236027413526785121436222618910004750,31885849523972140216861078991050255,1045417887567339584087673761923824240170512,33183923709585428626567723789522449,18243686611517535748265115081422649414880794131,1045417888541014099398050326985730058032660,149088332559911633486132620839815774515560327026199,20528215263192910243165605809231384,8564177683784798918624673400602329491743905306,3723877189607782855722345993755,86239034462085451277301391204112160010615847392796,3525799527258447132141183702558,308303093241988962637878817,2476177510334664025948669974050,10526997206099996416528345233401997018768872998,61151384419650298246720495578549458472,1388479678179248478311899987806571508799017,19959772942531243344146863953221162,310731571556935130815665708,308312980876996044913448500,631625222361400860412625312357990850500149,139581970847716567459017797734227929616336033781305,271842703028949223178759743920574502460,422945496434573342670480918544808332035173309776962504047343867678,85080409585215458709097398054878615333,70156628493857308965744880475182223934428438271782,2292226439374860453044721189430931254843183,5082265909347024365172429729487232281520630113186123781334235967854396,6228783314758051653227638200202211861935934995940681717573,5709682301696517112872505862614483629014390599,297423351251339651318585237,422945496434573352901170813051953877650588227701178134913736415149,1399409258295306448396960306887443931731889,3464769506792024823156579818577997527200819463073027679641788027410412,6130703584064154262850053304521993805474700141653055772660,2258249281598848435769336535029,10385851610443909113157687534589942,8578341582458563347083577961029090455360576674554866198965756360377117437853087614707717747251199]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 50155726194694134033031573489519919330104443910494836331966994998192888163136753836909524898693641725451363922788105952146346807016716947019169467722347607069799466865441717248168548033123951576430796966457834973044521240821140501576343110267182746120503359192997994306697553518547897716472004297709909153514870001462645251232435336594134652015143889962178513939114440263640164317745174123236853171131560623625613568749242347858085241235027618300857463755655232152501572747740582819046562133556947487681116893747483346413428952897838906493379926053795564063649774632954550399168069996299350246478602273169607496361427973055044954631632014214083539071402692827997733261046747065571058818360397935758791644973456332860085330783862106220120041797301056368680143611678619879407227136044945144927953773703813295468857670184833376121832886241545757035792224658523590736044842632427914838067331520156065833088181216962878970289796239844325331821149537573524485021369502334497508116832655760794898381459846024151168512779965987422221997356449889361535044993384443586921761468374245472142585360519922510124649902255860897903952274455203580136306414381284048058361819110256342544079017295769605538023446906658258433690190009736827710900279590669781433961685278400596881242748629394686426870149496708069297607888704956117320300213330036697925854650286414427894985924780150214008629559405609243052244670333008796536475513434356572481829558669120587021268904284533157581209940197063854498074018903039668093895319710150776140093842195650493202501110738525106287326060117756571531636303135422149286679907037378538685457334958405401127855120760315990780674877600870179141558364779827207581692207983758332646324331192492348290021827177838619785876213140420400055027195844997747708371950466095425729669813573410051391077808530029047335444194977350898841337636638044315655976788516290251398591510011111245697922201151973618784023422299063346292495720193195390333129910557081184683455802597064337147839940983450777248995553137350821979736609033712505749511614435995375454238548940598055010641309713131534821973863292207312680670727085469299957080284142620705789691063933612821681372677157177752339033200674131110046448866579455622762140131307826028853567476890623994308472071207073782763228315418618748416578470424497479329859867360500975186254091079824058035047723904727328725810037886079104907182253077349461945414176601794658114264526140130379538635835429698928255565219438329097632994139756500917599525222616731752658362768161514532215803904423744298303638762926318823070786231701190894472466891695019706542478105958411845565209260426653238572834065247443988336111707090013291301397897977526255895782286472132345375256017484493363240757595275408883185254901019234940843217271480153851816000926470043438886685355711493997838283869308687606443104917114046578352007219407387084208726570515185329394501247241196280508942988768764521637183539554900480952133938169324251744561654610684748317994645498589602582314307307266)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [706454823832555520947277273453848216498684714333247578,3723877189608089100496201881691,10304662521891426120983331533133916,8564177691761140488618896877114587521797527647,32616690140372225726565,2386991416988733892787251746919,1812557013401001582687419668598,4040782583748739252703300098184,10385792160306032874743317551552650,23041778053986333115929757148322102,1388493635397683148625697843810362191780151,1822468996195931855299094812984,1312271049821390833731057080786521673439547,3549170796561996092,2129479336930903436314551294271,20203181662396659634396659433085253,27156904261108635736391,18243686611516318437253807616320365604525775177,1355812571035928406527611609853674123172187,20690444833085301362648715664300380,769333376291930731295465842115558753395398130598320478,61871822847584039994730934048174569593124309636803080646498657,19148892559434359068941996992371042,31436620943808122165606,3763492480381300654490329717095,2337507670653596743769121790312,301057360662522765765613929,631603954388920033909855359428586725710186,165508034338052763786771932746946189676,11107110601842811461836243899350617855316990320,37635645818847963879793,46773628212513748399704158986458145880950144899443,78929652903931938105674902146845675328988964657527,10225384981258663411031096485055040515461745436156066208146,7552712757988553242054139269704901299230664407067864013216,4708209471102550558317183157802375693465045580829874657712,17530454770452222522262677401504685756263602613,261208879300383400614846670472936855990,1045473720985308705425324419182185467091387,1399410589551543200930965559603967788325312,163510622254010374931683968393425197511,1339479017504862911887697150365171695229387,1045473723094946712553538922791255473658316,10973012111399755795027998877694579765382486477,91352416853920361252712808707423496199282949626318,18174940631905824097089040516159951,11107023490221493640052469517211762977929173458,68302419593763978290010234327114137611393940954057364430068179,156867727846897155285727877211539642839,939963325915015088207661197750950611470280885160516056,85080734143368687593267697174912047580,88064038137256063438405773735299152995359444179422,86237161101476818071916286153573370752111634029026,15603808667061087821849635482694307686199283174457712635640833581782023365984844159464,21238924854895283820232919590627533424462977804383822046053019793233486922179429042146956376145980518789231024510266694867455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 60298577065934635236382195073073037772494964026122088488318918339786200573855416564838683366623058429111010047546762960660224567398936465508028252095184377263193164206992244714719002934096566404330850779494356145623427511433026372111485915432601652889206813180512447891820568343865700372471567101772478491606596942536851929298363941742908212848125865862925472707102642685197230591857900517109871259663463212348582659263667511569668142575161812169494644855108880157856651144797547670778247555397450822961979482835257579233886894675342806542383226672954314345805564440608439792144974197092632665354659660164539499864168192958484257394489307853624888986004348799285743990269207635503324802743441109657058876195805376658422890889634233159613691935094136067313711806964918256690786649942356181440318308428390377140741935983829007595754945595752145364388469071115264217730636433094482388423679256543615412993924798654511871835856186216309671044708991960349359912206697545721836291722007120935234253081333017075974573332901777448630459175050046447628066929328786661471504421562269756089645181508125304422686865184803003815716980270952826458357794315401850926270358587622948535904840425231493254048423693341255495374241696591603452674846670610506367923964678309565256840596050998718917808394763031294660485037969118498744895073003797427089557213807773501881097469504428709160695788333876895001860065508173104163783198653940111248843863182903660160755427321671235872356276150253217078437187568162094328338914919081258730604725520010972392308705766300172503432786750558221917607215870488059895751566086350706050213385488473912539334767263879569518383733089403292130773080916148405330810278522967724437881146362185130248530482760051309160427270876871904428042223420660332892910755462423261271093810099234215243009444146646933845804419644900212312003377470305617854358401754282689910507210177732329004575629935610081427414386840172773940948401184725882683074148338306924293468660348285420038472063223250134946643714362970279416311549493668008846341329227833806593167274655101061862625176510660569982389233607924434414882727002407813867372444648022634881735799029428051063456737374602588522341602758889824341456687425087825587862142585082606531763733967129674947164400592236864304345500873944357955170927282493064358477995592387062177779075675327623651684366201663053867902691023741548134042722526716151883557242788600590869759537370941892005982611440365533737515704859732227119911388891805977313058627916695930613258844884756171286451754038458028341193406963924618564660642737281296070964187837886533354207758323225490290510335186522385446646880705925694643497088227129935250710313785115521282890046132067598720378124513301857334892874351350442929399586849244348129848502486162985375176339006175906045916248394148321098413960420698657249512611040428301997033408000485068475304644586709682000622010496601275203890814185054015216769076703283405153766934035209057393015974047201549158281182683681781022751190849486615273707745055450346077227846990058746042737292808009957793744)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30992789678531565876379096182626850,1901675397012191247867096078896,160191122354913103394714178018261080642,252573928583635181723568270829062888003,3783299521305122723869572930117,4708200486886075263484637953751858980217136806171339070028,3763492480381156550302202993232,302259054529800367040469585,1350403942564537838235371818403174439131732,84045845309455214612350730894724515730070372883048,2109697680940103650995024861993,18986237071668530625734875648367402,921962006456507968910149039603818748306626229120998188,769333375756609400691186921425808648971178196918508333,769333376514938183280772073530915936121881745658125102,769333375979720298516037118134058697578321069514595119,769333376247329240898404595832487316850101407586360112,31731696813386354170674,36750166096499361028915,34831578539479455079220,264782354121709476276443957,221258367852090647583955766,454574852247034997724977975,259946060457416992473520952,285340291827831633759869753,20203617472906831516939932925958970,160191284693422927726531352298708736827,154207811155368126830118547035684608829,162184477422205975481192584299027635006,3367308141019678125708656024383,1267801733813660833923711408960,2387033736919700929538910526273,1257893374253856096694876150594,152878502029946001881809438293377424195,10304662521891426120934952484346692,2227012525819863090485083991588901069462342,1355841817540865734381345147151175638850375,1355841817540865734381935587041538048269128,1355837828396178422857967470362763764702025,165508440006055502898292060618570373962,112909565666949860211867675157979405747067608570701,70157788263299990480607509934066420204546237340494,2466261898843615327814699457360,165506167989909960657036322374332455762,10304702135972683325216325318253396,70157788263299324487405764427816379472603009719126,112544190219492215484630932111354116133993624836952,1372184677047283867656652486919145144261465,10750004659414530742772284650541872218858593115,2545513032424336043826134096732,1399410589551543202141957594712036767439782,1267801731894731082500184087468,270827720116710870238632877,2466208699613469670443574369224,669752798192495387308341656812273738718161,155536227854777360888154419647360277471,93911471977828523793493732131549055546684108348386,90989360983443085811468149734715592183416260402152,1285060426521840917223159052494453521685486,127827554267769279379242004185965582213168990409041326589760399190597589700767823636110335]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 107018147470760812155344626272864126567310654124260622811293675980157045290235140563508929125529927722440618173443752749318701569563493746286461375411017489757427478071288901437355031779771767890446871212662297908523770115215467998815785719227686959820584404260497859162766382275014350682327020162895369318669033793668426575473458828978142141693950961688837536692951920125407891440258112756624714299735003218847783040485367432990718656549272139767618625212912674117656765964269237954771231279194091898772193315050332954822092055178482314060790143571976105018184355246740990175271468092634764214286641297480630094236924495961098680718500316458808042795576994645310782531740332433621555131236599918569423073209763877483746470171171629088385360341499094914089489379808743653608828240005932293389192158520447059960934762925525093934797354204374087899361074527421806155358770577860138210468323295965694742528105641489046600108295756743677305854284993963071689719525454939540615127821325433787746927987085365233274779202192131716906134088389278859770585643314046475661585545022078661037660880418937084904248300997864606318736832575336064264611619016840306349299317777677068860922063879747920910043836847402148419523558889285520236829803038660599529098806253475880471485050298562557905016310537105902109909482433440320854030405543932830423547625678087864262329737866327842884564332581299178658319969051818701128730559848895512629280949541783714880730902222288056100279170101849383208022679212972521999060473877950583542392747987471043835509089792943747859661221618548328201765451980600687382832063637243341362809111465153191217438890710904101647464692104240817991169361492183943019387763629244528288371054430114798638278887717457021319224339053541803515273569392786932338064711117298437949712971182520439313315607725491314063522692940397463307491965386020827983733456573942878899776757449417662099372563353575802898000861739763752995028555081154663014664178816014838210986223325083428428850395928843220527395088896296167622516951520408474187410742531229957901966937132862177211384156177766300506379533508829455909373005985207228715964003683820360482618783985055754698100829731830087113168358550302687815204799427225175716862715755134728866281037731078368127266110027837886651409203116611331664365914354986416502950621249239909947941201790523293719900362864232834478430049714596158375463503546419083257540437309346917790207141902253815627088985178009416601055289258937091756362819330758870092120753003684850209965201311676300077915050774667767017630443407543420099817607878040543514299663866763395144453463821658737901312863857397074972936142245605011939160619357541051923192605376104132913888928461234828097182494194269859662504052797346096091190725994897174200336381408823011493672240288524947166555484339887427635441407219052212840346850381721951368254255031653575998813153161797120493152568995890474706799795406287737583303596644739562532501427305990627995018007982649609435684365739204435335842422176604571245921309274517926445079013350831554198926860907039736129607128473378092880964869591258682106864500870862630150938332517584)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [286547594045691218167340043,2971186666981141018193452112976,259947093583189105867463763,2297839181240535336194228264024,28383378342703997578481675806534935626145954053251941490073207663429065831,232135009168210984311364800,1851340784626054464984206805778353072544961,2545513033014703918377827081645,769322778442371257611460987202865189964477435864849842,70156806839923882990356278285335117566760517246390,2416739461273719729719708130743,2297839181092961383599183142330,18824027328157957710540156440845755,85373291807730593356068049417017867971049097861900091798003132,2268149173217211279009762254269,1328614575402279012299255573766702570151358,769333010381129283249664554537082937003660603760221631,1904766324190750158566119322248791497218628981939484725533130617822679256332672452,769322778442371257611460937685263618549266439899880903,310731571556935130815667656,84415389364680805607074517873792261578,1904778086312462298816209601489481873966204147655423184136950465794707820106390998,20852704053085850249716380158565848,1034925688040296275663052276116201804114704381101988417914057010559455964234436940806598073855]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 28025361271219041028394276080432092784071500381537389424743742477951853856811477752566207808371589289338052647671122321479856916509883762736698240638804756671522154672115803643470374243915432613963995202808556350586943742506877989312368274789378226086416371615456787573993987538137602530421528110115816037873513955989080261868561357984097882563848929803134213310619060822664507629287833169906813611130855338038610124742329836630183342145040397476983239382200233452591622478755215746383462460728931835057207716350790567233799010235035228537665991786708769512237644127401014430538077713325822832054325954178694535958145666268437467578192413444503132216524338733187929995793567738662683507902986946929644701081733853040322103096471086288322110280955559925275514588906698575281588292626756090922172699716660775154888666121440096199211411362240014103187640770840102886261979359856384988252762063222587299572820456548244395169960052864497184366020356885958212518167464684096024580532255079916214079111971714111424811943521849713845545561115699780584410841270334120519308718255435871431763412513891835037136800261752674429219427488564838206101479223172873567720306583400154209087009383015929281651311010758193373429371752358759997072601120148774960760394370225642678421242782016100502313369776336335237673656240603257450568913328525786842638985025729854423030699552974837340130900980026016760232277897161763775223009688242111770511737373144444630101514367104409198824726516174035828640688707854609029926503568759742588123098258736137667425468009335559045101301698018248922041844656016761501969039467051455591881115760095528144337011887155308105931683662310078405165661489725004993252002327203757438121813395550905771151441589215034479305752505176051745742319936904454317067028459773394130636275613374775957284485285236946652378253794537325716923868295184693273171485269565291380740286882307545196387199055763202454405777406695347929411340465504037590349195300251181206595738870597169101416377943785278648413939868463553270793535743967420429490717902751389149371215307126056261147188938485592420981887291951680217249049622839722564482939769854956344527154533447773110282984464000041589617612700988639260799805278641785958671555223447499288914460026041583554702888250371836742455181069981935142793832398234734538205507866438959701661879495187326390651337702392901821451730695255706564721050408085991024649831331467621371236127022334326216567906934037943640373325054202235967880694618977245391377662066189935340100622380512086532965646300625258696282881529685431464041591106956414783869634206326044315577603762514357040827715410030978710429886812084543250775926531389337126835822465267497069118467508120278715227637286408642500565818247071961395017325962189056376661622032864875991750725776337410653934648606116996636248271483414540037026830964311204092604055827697451608427117834863029824660966706429749977515123249666582875569731932586516286845)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93911471977828522657649030566292923810262736084613,28383418785915007419083779891367504520706665518934047032199089045541658246,307100218206544119268908681,1263279692931679371526087973231215791349386,88066090088961827920267897760843994341866429488782,305893801810840989211926159,1388479678179248474685122528962683984682643,307100218206544118195166869,11374741344233143026665970424520516869722545817,1350403942564537838235371818387785034735258,280497946928776286155480731,2525699947904433569438148828828,31583672463447324008093,1361292982525184873510027553890273642749601,31731822944967077961379,419654286280940115933173631731898747582434223721605469794109234861,169492148205331934383650076477307756210,304677644092602646525288117,19229834001948184766542715505778368,2387034944959824541289252134597,51629137975060916522983240666920293273885660775411145495191540,8511591987586642035512573284293357810795662724684039632882541422111661982161259022853540935639039]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1060601891102772932308436239370018678076503872225951231059486089638309411970711658468750737143988950058856075926588509399125660252714055433030680871916529431119732560684156929939736693637947457410720437206104329006444164834357030884363577317782220516425644808566972317596947573374192659527264285777317166117999976131770945301467448605151067579071034131800998896389435956838095430055325748287624021923135950442148694646087615451300004230009160691165639721874006837077900260959299740259101508568457757861384960225396554637243748592131908724627508622635227355896561790705086803618646252926871361094177204772367998264289197027340635856513624463608431178981960131925903396624745781539696500390743358851088840838203390551678873040090981972605549405645535793413458011738679669888088132470017343784524070295035262624390751447654575161518834959441604061495407979489870541027560172926868905748923916569821138692139093243260960120619406535269111382096571273108224213672132403597495387098823114096371743043882231598580575732907237675469288024181320051488907474218684994102301956700930759373763416888573178544919722364573650464816987178268620137805538879414310631901700950877346012734498806118882063870915040827095650328427591835573582984404707071583208057215010390307966177658436166349090664782106237799639074208556538590916751038790163663752330882262157953849694014642425104948863063294409132527051659349190477888199941610351295695248738513765275514321939807838548149423657048980635445751703529189800094843592359264711586019080543526089423699387852611671190817993802447507238943877452194286145165062007793247773349154665771959575282168137199907289164647458293345015529848705224863458438546454219146570733190665711590991951828109679108191795155181332542638443188466280021680795615778126131047269941629541721838894773162305108752412559861605851659241120821647843363532909148734718362537479439333419399826019506947815031681794025403527470084536074249924571914179313728338209817416966780943813138983562193899095050767041135437585327829090519614889237974212136876181957914028903670094524408750310185320583561581640262985782077390092058800762171684466154119393808029272087479743775060159252044043563006396327703366511347486231321824865655196506259074586518596511401503302086166953983888494117320163135119042890756959862191110914512093194328221211272113297565871775895940967747103740259129962465101862917434738195619680251382127986782482358460409327894847021192744763710610525026768186918968923491004564569200592370279040876930290779484464462906850931466732850079628359780471991217847326705313289054303945658805034992419405760781406842297691797870267533195800713698496654268609967390912610940065791405535780528043755848550225698396236060075334770632084133656879753762587874000671642229913851368476434674294212164310809019998275703838689087413360838268025430010469508772300046598256)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [167502849719004665261857977690802266282,32026880723170248696099,31140950614475461435684,10973240797101630572086985925557503430237102375,93912854950745110769308796068974814712028066750803,34535710009978527064467,299844891680778949317239239,6302385006721303286496977620473664979263293226968943600089,163514598081719703039046286329964929498,169493851977261081498000634104441217501,3437807917433047079545455851704431279679414397164945358103187379069409,1039013688565101965348820054815207578444706280488165934973643374944916321743478669612372632063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9073629914570862112121624670228444016828712892577892766462050249233359625491286510953326200249337316297818294029148365397721716084014163775139303764860541954477166237584706529421026274107989998931169172932049300747892785189256555744699555527947043212288704622826257710548487506994589507161363946299111553111495764287183888975961186093838473141304799304253696508838448634381860442676180838195053040795539848419815996652019523571257770536319140059968923545857427465742124397666214483599601911539105999061842152672837946271132769708366645509727399436741533803514850427076260986320116017604357314756462051001543856006633368192384998201039605744892369942457993259954839579311044064844323073149345799624475425602946949486212575455426639153857888940183156284298270754084501491103798755753948839253541549993292329021225347588815554484207386934983991690276452657342660302209517920475935300131067618831397635087734175700708775585153541413364492801006543342915420197685062549666016432747975749050284647589354975144120220539112620594189353170649724653510026121189126354980004551784184698861468430463219292482974737956988447043705173389056084766012456207986252350719005129207608974752255325845396902613545357272591557376862117524654067780143831882892712573732077296389503201993532293332550135934449523427976732673048567934663026769076232119184703891649742123846860878664663770217337536199076947962394427166785379395233854192777522087911179156792814200376036928246400006540525807067246017032418796981538520962242821502730285334981834559116752516524817675232381633342568728660629557120990259867368230300643609065569174759609618012748877727135459496104225976320872913146315807787133050313645732117565258098223709325387804433292584992795836687170859784060037498945717584630961384114477588773627420537567668483875298692676032815155912784280691232243809577941860549464649404837459142617220576760313502776072070386565711130081480740007142776890732414821789952371876270552735145740099331817252488216441257987506341660382783129106004520619459088973356295136521936694555368704944781976140002644362417671162967483911125153077216596451178166414062947594614131001621832685928942674607129960047287022440977557961346074513878415080809725712709399297711027481600254093806294677909209844738739635816945821596774891799779957261868485015987755277383777724602068945199912206363639430322749262777294732336616450663442799492608801001818731181988790844526125643710893487048620728122259469493518207391931724263294602647238833949981340642187703592429699663734145349237474117211108880043812624820668060442604418572803622126142537768463872517918207550319690949539733653318412592296763827454379928431433104329901715607806784489438630562656315658692672333065587666292894496168693456066895338043575564724787876894587161989270837817488201898876795786759272)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6302385006721080104817097056134512218209517099888294142720,252571494337839955330280902384207962949,6302385006721704699910551171690212622192200897476051247990,6302385006721080273600474443507234206666573024445592413047,19960278077684648135623458087248760,257527913670269359289574266,696981373615817339209939120385329359102844,4708200490174587730168965176745914930989193377961111397264,33832327020622881016240913838121873,1388518230497209830032462206716756895015826,2292222449743672630152914331697530260071317,18422353867429172723648597384252500375158006678,2525623776427347999349089084312,769333375979720298516036949721013534955657520265208729,37634745028553745441690,93911471977828522657649030566292851732877488858011,10385831774383895787981550281204637,3050387023758976494331505845151,3050406367162404157555710796704,473911613621687650901107617,232141652212138812049335202,304677644146900954252747683,34535439787401395217316,30107896891158667109285,19148496354543554003092665999434662,232138700336730668893873063,291379459914943037265290152,284125905177403645358384041,232139881036389398850446250,232141652031906866024293291,769333375756609400691186753012763486348514647669121964,305886569966530951894148013,286543756852661700726760366,232141651923820474967401391,232141651923873251525534640,232141356775963674126197681,769333376514938183280771905117870773499218196408738738,769333376247329240898404427419442154227437858336973747,232138700336664698196206516,475136182460442759760323516,470300479181984243061498813,479971885738901276459148222,1372184672503439754331684571270876461704127,34535601934582582518722,20527700224519338075987461862204355,232132205263138170349200324,2227012525819863090485083937539107129467845,34978161645170424456136,1263279692931679371525645197321452721185738,10973240797101630572086985925539460442811179979,36602159508052907959245,152878502029946006309082059179198260174,127614975154847317939380184832885924817,15577900838654786720336648629003218,493270070439323704448000979,473927257325489637652702164,479971886423562783526233045,478762960676014545556218839,470300479938712141333275608,475136183217170658032100313,3922026174300831204135430169562,15577940457572337426774320805454811,15577940472081513693895267054527452,1682483638330546918688232574334658287543262,16949611782730574608389738698751146636236432355,921962005609036087911129549693175211114711743388525541,1045432511915256447902407459933029994898406,2139948092096218569612143237457577560155111,1045432511915266371974460676423925157897193,127616192158830149749253019072460202987,4040868419843187223391062991852,127614975214273275823504801724095734765,1272161182876387139500201484814552190291458146564482031,127613190015554160474871156413774832625,34156746505225290970786595963872242,34535439787402737394675,287758586387105632583099380,1045430516774881512909764895010849514726389,696982702843813119293798148591810379391990,127614163769315770942289491918337090551,479955947968277950094255096,748378731548155945006366071413098207939578939913446397,3050356800613450082207563686911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2794246482092515851872393952709510293825790679247663923333285419219277403557935320128086439390939631596107365436001721664830017665999661464351666482258751762103144303864286512973153015084761819624326806675523879734575638554356362486921101984303367721512423560882413539366355102061884010812600576956659233504565389109562232043105777976356743526575774915746691915972836500330150270764371538992194332505689645747590805589733418353432371300931506455634881203232958985325104239379835367055600202371847745043842930087666112882074988381978945749838003374828355322419541359733504960462376039108267176168124868394707212468920566645688392110396729525940143632824918412953233384975335286315667147999152617499419975183509755773219298471742135079342101801785532931884620276010210979020194048120808255977855684997804851030931335865437110856298514213633951467043209139231713267371261678895992583447620231339373367566331104876823050602086211220710313208139677491297339003844274462583994626618151137940502704656637625437023190800783056177805746674349675725633982206572718246233380268498018728937160462297137667153371101931072061242918451370584889387742035951838089010358824475443896487579484984438333726346552434910451181159548758061676030975155633874561546484941740375681040889508486559032118182071142405151299953314791136203083445557058901372292018499403660243090342679950321483860518547737284860798257888759113056618207781218464490993446608403599468150108580726247457423903064161021430375362354152965568758427900263946989877262663914382266991291166126217569731923125645589328343827363821028487284919842231149949290822499282825772316569159871555423945838185643771566122900954293531311985274869129726513116548777134662286787231504398411266711754833024822461193949470106808678008822685900857018677884344415462827056149305129606001785200790602591663387669482013026341996278822623156856356113406426865133796223834113167697813871232723912889193347949746789875646800353517219741846824451356002173015543720422544172877983782132165460482676775928818014347993232976996380824307093721538421781430347895776465597637459488797422418002256445299000997768293586438330503184175614122217046142880752671559469385964359349055246527063298644695272395552613899860098727130364478941952281550912858678020955134495194955810845570826878010167361418095994463301349660621651415949023839335002236614559275817055502449814637379094031864142474606255331008513940303498445128337338851420458676559405753936913867663082831955030160536016864304020519947550547328098276430497310651824886096362686285793946978339541799278083423698828420923066426169212033094145856312203000272944801212692848000812153026260516107532138858203099237120141669324218072470155042344036558923970271026442666580231303525437331245470788578735393399702824887580078879151265228078008440413255453336662564651938650075631857113797107744223968845949052274142917274473032332623721730312532720312219282261287490831809934158251330365329127910986421217423075910650276168811015706241222757863160769761069102286695144037618742657896029695372549965942768529513859321373158570411643405284699927239841816505041279815534172135132104463959099151833332457321000132726506184)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37340443892466804990977,270827720638989863851303939,3783299521305050683868794790939,24339891873029890508270741239014429,308303683645916501410685988,279812310759717196690323006113727816746,1339506933239945138193621799231560516805675,8564183137609780791461230123354799455544845374,3763492480380958365525487559744,10304662521891426229021343541240910,3783299521305122719464814519379,36602375933722696131671,33945864616762796942426,7356553320718434519687504871884099470827724185669857092700,1901697157677178520362559743070,36454369591613561250913,6302292200999905342353088407165916367477450678993299612772,164176939994121418006511519848099488883,28383000808003156778158338279237051221775840788032279463571641636624311428,23041778044314926414897535674623109,51629113473089366483940266385427709291383711380902527084799146,34536232493511633544371,278084375564744252951897270,305892768649057679571952824,305893211515041631793325242,769333375756680179423506308213163868266860455457105090,301056475002731210129548484,8564145017343892426934396713643203384258798789,696981374102783342633197795423546388784331,162184964378319172772299240758690456780,1546383989033822052504971085845940027139278,304677641894839429151237327,270832296386564773354939600,307103760558005563345085649,5263476818994392836648084941240071403140949208,32470161148235592410332,297423793991242603572077789,19148892559436278196900187464541409,257529536695482281176868067,2297874244812247170029719921893,9679683231407135293246174208535386468493829358,10883961592393515176935653098496457722015261937,1045427857994480343859085291175541022991616,28337495925805704815874,276876482798848541182436614,152212184260128029954776365501509543178,696981371668339543485387276937086462895372,17282514677053410103883984028050701,85080734083962072817891212690069267726,20203181662396659273983319415727375,281713513864487812422706448,2297896008576269410524477957394,6302382017585882362294930942064118006173742820750472946984,304677641894839429150713129,28558900489821015503961362915042616,89892610285578024314813813035290282851013834581314,2169103090184600058136874722642,8564183137609780959860970608509609967591662931,1176157438439027450944571241924357982790997,574732601542172836365763706363120537214392460075345238,11240621053782447811093171328805146005700257111,310729210013405725803423073,310729209581060161575855458,310729210085463319841351011,310728914126877222213002596,232139881000296830157071717,301056917274132237923657062,308311358410205264472974695,308311358338147670435046760,93912765595280592770404087003188892173617544996201,310731571556935130815669610,305893211514984435713844587,310731276336972357424915820,232139881108508578425087341,310729209274782401565828462,232139881000369410810062191,20528066698293033762295662835148144,1399410589633207689896656520353733568111985,156867971265543508688106223113831720306,19148862845247819802993957906949491,310731571556935130815669620,19148862808976945585028374506513781,310731276336972357424915830,20528066682576998107303284540712311,2287990064949570415098832364920,769334106730538963967820837565336625277036045431383417,769334106507357284087256498412575571500908964781925754,769334107131952377541372054112979554184706552539030907,310731276336972357424915836,310731571484877536777741693,305893211316826052109542782,127620736111931769593753142673377600895,133602992289420183425038854721934206336,127620736062405704803730866324807624065,281711300255198967276512642,1339503608385034296468247918203407140136323,15578703124154517507980249475851654,93912854798261386892926416906824642839824116393402,1339504273648158446061820042954887212836283,2278072040772619423672109639100,1219699619318030950772357344876628433348029,18580846421902980633142356317578686,6130718568842404510864169448735121497587184156329721112001,4278474325141597772667568858562,1355847134209093492279104628870811937154507,499305107032317927720134095,1383075040393938994132938748310602558383568,15578742755162507290432899148424660,11062421990519836482704572960341127273558058454,163511271310933197108482555917449045463,2416723743319369188481472013786,769334106819741944761943330131479498367629491455305179,50624630007008616806681956361233600622087101533660299110688232,422945897874806352552162243782167592730176736831679013644237972975,28383418782623998770325999637120481801299440246290221898250122870010062322,9724284716487041197170387738621021786194978294,127827554060240904793216216118363155761492108595249363403059238564459297198701258883376639]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6630150022802483641316969880258676801268354629808689507112557859328625688169233141361053201688837676007176360429560275930786036155952660681666100150621516524722334710110165231214921436682841494152584167077421106956945003097837233301224459390749355408364543960480313464988381109582286976096111246654698856184479198526560131747118572136507007938744753668634789191234129049486417987061209619443804792949097556930515774311934806327150836171253717389302856256552034833227660616428920297776691563585778371852648185408844156506533087950478804525254544095482844793765206888999086746927662749657291609524002313949345839626488203681778660676856230772070708026565950631803469522423040086696546054691550607818237525281858973646555392108963193972847809999772351820356583691683250896774078475078940847047332029244642663820752655556270297721458640119918380558581067889678861352151320108046738046980671401006438780711973070854247099425424114789863692418916082292845657394904040934195582366838735988197622733436025424637434614250050458771632402367078607475887740224785275515868239119335040265970225963973740816738491673352945501389426090117009856932835520518395945125801105548882836030167313413831608175175503049975396866677564884769804701524043468903781809996276680381205601410416098968325945304560322638911022375586526515626827839436165029452620381271063055173309746948709437919267340820315891220694925848824858156942013430074513913436145478328669208426785355220346044618893044609114323630968803075113338709042745906314548035372097581850647248186128343107999021299882127964315976218139830765640746300127385468488920607767281425261093410415265414725431677865774928226777864798004449982151946733959783787604024080361622825237286083954125357350106720115353989723939135543284540095132547883873391226774400639112175061461294783188723659625734562286441939855540166743517801366063471008310587919940268198397632371480503135958393451065616591315041315578167103699879905338705560721862744074669827704753352492563997038411234665316333106886976745920101844688582507427428136760825190390938322837608203070637862866343488059024010628432834251640246066513519627836301531534796638635353288224737201912418878535659383239803217474708296705307962567461922769387169203899577554257309223038707169769433251703370635800224727627142770057123474884262863937198913092590686484288240088042641564069848173059782338650543977498056781210701422169093678430979753143351788011201236215935937425367302207233395955840390015626543932918928496490399686510092440547913713215969383537295476774837159888912535661493654198481327225097347299278647716027309231099622620937629637897676575377676597849988092682089373383476836016943708093276775599233681335946435749745813954393310194506360973900091323347401056046488479947366984180359447691175122948705152557663355110579013299668700797327132557528637640835280641661967444948585254193072284574900520926455836590381312718251250116059208103609866613966289409865690349501741017236371488894303708232536295084895786793679915765158916613734505490480024683202336611053771741614280841077165538429904909266030956762052920703649205224555787091422755095272796222284379524476006540195937328781664258316028889648908319557863045176251838893231021460135980900037862720580538835979427788909766790633085257302792575124079355242801443547391005020834729250572768926841671274499407441365836000051385863018481100988368748484842499197106478068003891566967016486)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1350389321055970062573287264869282592237057,6302385000508270887579017952447473123310726459995194304511]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5545909046562255328017146540861016704278837257530929919231996805828950461735870975455437254951020567446524580734301347061876500879195350696879422302780147200753073385222656527379665872184558059079733686992479414526831134099360376911359734988879118012205457001462645199139710405902651488742317863688505971207551950232666173774895803799511271308660513364225135123906442159048031824705384642392985645363559084244103654389320698054279904606654658367005876196377253420638588492988192963122477428660123303942893336341510394815476122995933911048169703594493247635512372457707155748403511636964780408035881049093419184961916672382970376005317275162627413837015487656596147182921276583110746163775978429808613759991963269002829350131755821229919255046890107182531239439731426673338697634635239322783034202504579841835394900929892211318540106045541591905710345672911137366259187645908920959614414635455792813413671447952084961454139576664712029777213047607328868568457466978568577976504158119503030832883745544577019443448495735406364416952011414150653761352665099718646006611130184035404988333815353907929798389420691481931362738801376733676897192374905069580001303577760247414026634718900868114777064420036203039297453166549073883965845878292561215123396110104653080329577289926541308203467853547493515882500827289513359799717691550221847923690855208353624477873188976096730011031985993949602203628665129745781656074663499456194764735189496123718714619023200696011272326715105177803350459584271153472553966786408448209479863276889592035428039675475050391605271030978533761774571949853471711076111191981850395447327091843170340758621262749794436765453678759187854152411637367716486445642719654901005735365527228994773865176405090042074803657040193234991837032465824720120281605099979367589018439450473141664041156725143327192603056336538028864454305947195890938386252722063945407645720439703770056130908785287486027696432185284395799309948827637822054516665606830093773667079537315166169232130630720037409487854120685474969785912973782134311312108403864828579557860732866693246002957605263273068872360094664575255700275726389915316287525341465376348685077950076049863437913204376972880439599935914602732505879259461277819893094817556206039249453518637045958015265742352873271631538572195880881715927229775774799276226857306707792154197375703076406241065912258064164335452923129619497049751068337943462164416144534858009435186057835035077734852956994035215978588649692179824311017944496519141780948205897710012960672836981702985822965466131311262734719871553336506263037388597804400894593298260573085552802429259941860173193401212855160564565347244430060843835926156054945226131692083824583979294361637448483582111327125633561093677200447039731049404880029013000204)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93911471977831183060751939280644242553221900314745,93911471977828522413963009713044405471318440323194,18779476128124294589774916313937557851185227914,2545505771636276855398585084044,1350368053002934114282392929903186196211853,1682441102953463015569633340165081523169425,168165922263670768494848444349089327250,84415795379304339637605097185131407521,20041358196077470579637541043972300,295011698492808666714122524,93911471977828522819908346088216190695068371167670,11463802731668520802468786913889338817954884023,163510622254010375817307827911209789880,20528096412484591623607817575868857,1045427858562486868522265205786009086142906,1328608592821474020621880139935701079697851,3464721782539523312077933105450788133859142140723259936657707505723836,628634369274411299327628821872936849318038191030508301989771651518,479956242719760796774640063,36454225456618975275456,310731276336972361183013313,310731275310006506849577410,34093708813911246154180,522274697893261446858844613,769322778442371255615266105207675114172514796546468294,769322778442371255614048685261271412245627412325247431,769322778442371255615266105207675114208556787704965576,769322778442371255615266105247574388784452006700820938,939944692393636229937493985657758912722707768419461579,93911471977828522413824342294757058560510389037516,470665931771575519280751698661049322988856649925738392135544547789,470665931771575519280751698661049322988856649925738392135544809934,470665931771575519280751698661049322988856649925738392134470805967,769322778442371255614048685249180382927823275244890577,93911471977828522413824302398581463596686323263954,93911471977828522413824335041202140872734266993107,93911471977828522413824302398581463587889693174228,628634369274411299327628827320777871172154310733317133548202666453,422939670205163310535427156898710334894810216075539499976720263638,6302292200999905396805580383660244514623824827869769411031,422939670205163310535427162349210948674276216674666009419724925400,422939670205163310535427178682764560879322462916773295524420692441,470665931771575519280751780340783113274026847674002268052731242970,467374922656933107196441760294605393963299222431015219085028403675,628634369274411299327628827320777059855963124038060192049331612124,6302292200999905326000260664503430346948359078221641066973,51628377710591224430594135363612101427589137704533630368262622,51628377710591224430599582539938827987448560200097462727125471,422939670205163310535427156898710334894810216960983215514778741216,5675491713105414840087941701512106762807566720981178192584992740813281,628634369274411299327628827320777871172142221475247088046021978594,3464721778320697839906584823151317419099285457927316725914578725775843,28383000808003156704484806566772151286617484599157224869652198885155023332,579269232554775118062979751834086117605340193618132314738419214821,5823977114473812606947402887623561002565350405375161118874064588286438,10127499856820235947287572421514483404710755357724131633639,4745373553088717767171930127106511213180718334052073358365767475571176,130089346144045516719658412369343649590618891495913,23557469114936845863310837550770222053690697042943958569229107490087742126805226105324,1434201153011340784236402401726251622319862181601428053438129997413275733632404004770043931118,340178136234763226832688440914621985907852246849766499568236011658896928057842,42187652886257004423132711753047458664349400842116185891571013320751098356,447628867969078634690582130085307103417643093233238937056273770998,2446446393077404333650711947767,2608796699880878412361930535055307362689376981457764759141408688640685555683830270,127614163818845461771684658819400608255]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 84283543094764237171452601358891650289048237562341325728279841392831979914853188669597897549066363685459856616444990167783805291510593590413119297621263557277686570539417282524891156546924597895695752297290548149756039995356787717235701268153282925742568565410911052502643469597223541943380840896837008262922460233735819475495196948898619082425863171799826336695668798790041979104991720510968873669154549141261283248731094427445692396101394983520617419781079785499819398546185362615681466579623163546949861592024431740493182759062661834934670297959926160033882974534528330499188492141983545703480940259212917967989592670947420515855574353009456552080335663588860623403931850652972616441857499158153483211000403535855834543950938676428589503174703423594908316138673128439615132955679946576164280063722440405035194505715564329871161770581088946972092524800398879932896777489258835304953774550102054821143756012648035397926474848905743171297600082719748738075525936725251233218666487626231619666899945759765722224415691022619772499248069251771968817307799896569244267431176850521558958666806216940621549671776512431954485081388325207904511394694069850614411331642047363908183652353267150722080960000492550696058226769369300342525980024480173185311038489257411282896037098572321106735755497141571294912305303310692167459097274225941369016711392618461816711401913266988372896429071759021460951936656892166877418929252298382297315234270695708160454234380365211396575877728454465204950073053247352668020083381708337019377813111717858000241155805063485680431753772676690740445068044215527391516653495028657557021452272393983207932884129771202557127033199767931041660228042239380637633108328793180146963662476127774064943679246901488826158133604570872328637402309102210756073807039917096910796829853948191487690458291158909924771456060061528583779191364772935964735327444874375577816338325564837367459284902018223958295816951273199491310766768304002863530368546323080415653227565795832199333738523387853998892750904872071140247358337227109496615937316398698611217214075687012173851205055159671086065087381313213112398562527008455662847608063167630338122301385008123964255016101379796792540489123808300460617572513957075424788527690674154551672496101585297811921547296863587411892784377874964623699735004014846212601343839806218769741479717634972370119711671337663350753428938244208023301046270484295628768879562743173109845321019502725376933465824743460735468104709168609965337707352447088810380926948445496226062334396484801266442445551259848086395269503679893026931787802008657007668597422069484420131716925359273605119153064853743829467123014951139274313830528041546950179679033368082965163603158723191911254273905297141792526927214923658746701438877596461117003921715247194293407734520449203034592613795997026867844009602852001929659540718843955069706249632968251113406554175013270152700204511931222190871505110058924824210845760641073588810970990813776216898586511237963542874298064796119587925169879499748990141633519057678690204916401179765498001115917469887543820381778401773798651931525813959658648)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15577890950852574271802042950494720,11463802731668764458832279039387520524121713216,769322778442371255614048685261271264671674822648834672,11463955199437279749653052237762737654796823170,11463829975526252844298497715907202764095007540,11463802731668520802517151030421835262196624198,93912542587828607464172671646006201738590713457538,11463802731668520990688872705078095563562331013,628644614313768727649604666900011722068264414162574087738647817213,7284993845751932203948636300057735574227556355812308556491410169499435519740105481348964948036747038413695999]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 425377575509205528445999417435851813163480607199900091503892780012097964493693140036754429916424715663688076947734059209112970590929763188849014960566947687977096638760991907402830808972167341563061308625345729987533684967116509695458176752029420289869229034015386912715881711019710383647280041177506108668398416873125190202175973855908148118853659636859673165585633054665492079201688995019503452333239483411805099542810028513031381754691997757860325850237524263068677285678789546783844370467093739957080247711366039756787089681595357542359072924701155421308061253822899771419924381788386745373298722503371114183435994462995635046954722668479657368460430837093012803772538465462890751643245796313786438300277210392847236283211368135027043724326296073345292528356957782232285877218480730880533159838758640887611671832236010553355873635251245505348176062641403856146445453596783699021177835969153233745838083555382356945798605834566975544940773374296813972587541495683398643040315325494547230683338936510989519390055535840157853644462473651987762256955324793021035458452827778622251306016896606210754308040283034919536739366486976363941874445018151318578385762315352742401813590805222736253757125410216514794858839340228671910218726302241810829327263165886228827849208587936799175693547526430834064589768696408018032225994051296500950498303904746878346256255106851379960313528300306568781793167880293567930172010659119949969972037507095914327621389391587910400082485904221191808319967752649251131328800932140477150669077764880000541505755334239660542003760634687320801889411971732426004890062317540118288425767499413808176064182851427811166849821298237992211593098246578820001138945326778382271410210915633275062039467269178094276758685148976715423001922505469163978854089426681500611725475084450437330524723778212187653438076842901966570375129494427504625103548136718589030670407295057029589695167041974295689485545095162539112169796557886981671613331078542045940193677291351437693681238540858418944726247129045711896904404242164758188457788437844388923966487694830242198174185312253471654934942615652932772587607491349350825385842985159718802968272166514868753983454000118655341717823639457242925417480371155900888811112531063152833356775477198967042293160468415999761740609479051738286608440571030293613873489151239398653720053345975287974035893313104856982089831951706683503827146345699138518678586297110263446228173018989653043758722506358582010908467991411437925827100082595028285036522263483241492811891146899109361898429375080533272654348736687897970542523249316869558232250189156749029138714314018810115086080119687414003022556392647418272577027132839443821516499560727436977810056624060375292854774185270305739378901976098400194060045234435021594360360464164602064451929425576103284846666662760531746370356916355574441198572)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1399389981893129980770115590074382179806639]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 432 s14 11264 (Replay.Compact.unpack 432 11264 366149686241520310267942959336632692016190560381147834334539593513027334740528528534195353370395964350396447347265281100028718386694642162453465667038874817741629896640976686650861809783648069507739538360615556489333996340931729892304990636642650334285368633094959848266256655479439526992632023086273641518560003193367307659323280204907798317785194232921502120522816794409690753940771406190228108395834490858519756090748416241506232555440004493142734617366834933927293969757414777894860152296568895709678769868010356645210760246100991287174223777991512817016683361304072101204872717222759315647024960418475820114492249706870865674350818915988117770319703859072357296568395768643177124776047217353750801226548472546275199696267783245761302653354596011395661834108420628957635625901415024371950326849316004086295977224799033787250640355020456758716738532863393830573009499448160461061873061083018657416692827550691588359866763813672304818405073370318385398465291953931562525786335101311696068882598122553539637793743800630663549789766613297391764173467068415210531870357734331972147685601767754801659743777251021920618767486461553925468753918844184824205638468164124805612997623302506527484986585286186214828274769396891963440424061132583549754272382754142106072309787445963148758198320110101286294778074187855841087011550434863698623925380175049001503459920462362791132124153913459269417417504454564620445858875932125918944908202152021922577525079305670603973748429461110367135478847901560261840494495051401318778955606714411242735670145074033499407261452120565295719006891078629166416605740296568217139365287111874112152164076412911113406289927971081331289871502380710014545248035624328908060825339213945425575878997600947980990164010933195381738493187384467670679816244293163481899694414953981765168911839620162206251909966260506670027620227862682026360708614597100503749675360231998016092423468246077030534468551191127861931097053566202595824710485539009664868780894930449607227014201727610276384183717375865705688082971537258767891440641984556396019363507815629614466305324813604925973310940940495584596051523504171739368229036864330059740218231518026965036549407621530259197403124229961866049555318299390428818537501571909579407586568504606727974384614091764587560106164012440344760717161)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511847782520595442829027730227917897825969210654720 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11695
  rw [show get s15 11695 = 231584178501592337520581971511847782520595442829027730227917897825969210654720 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have choices : ∀ i : Nat, (231584178501592337520581971511847782520595442829027730227917897825969210654720 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=64 ∨ i=112 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511847782520595442829027730227917897825969210654720 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511847782520595442829027730227917897825969210654720 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511847782520595442829027730227917897825969210654720 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=64 ∨ i.val=112 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
