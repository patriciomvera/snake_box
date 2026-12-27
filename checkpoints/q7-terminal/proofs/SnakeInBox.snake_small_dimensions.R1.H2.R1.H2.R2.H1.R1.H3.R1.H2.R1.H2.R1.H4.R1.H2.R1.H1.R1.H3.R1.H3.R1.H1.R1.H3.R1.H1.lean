import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 7231862348606289805445) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 84122371432581))) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 41232558546947)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 112711552966797))) (.fork (leaf 25840603766799) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 12645793161219) (leaf 14844816416771))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 83418980732527781374738436))) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 99516339626131) (.fork (leaf 117108525670547) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 100615582834835))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 101715631349911))) (.fork (leaf 119309428007063) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611)))) (.fork (.fork (leaf 120409073885339) (.fork (leaf 102815008776339) (leaf 120409073901723))) (.fork (.fork (leaf 120409073868947) (leaf 1286173)) (.fork (leaf 88521223397525) (leaf 88521223397517))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)))) (.fork (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 86441664369572614550798358))))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 122606218076311))) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342700049) (leaf 53330676293657))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 88521357631641) (leaf 88521357631633))) (.fork (leaf 123705863954589) (.fork (leaf 123705863954585) (leaf 88521223381137)))) (.fork (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 8265006124671624741008))) (.fork (leaf 23641983311875) (.fork (leaf 94019318472835) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (leaf 55528894275619) (.fork (leaf 55528894275589) (leaf 99517413499043)))) (.fork (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 8412526037914533249156) (leaf 100617059360931))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059)))) (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 102816082665643) (leaf 102815948431523))) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019))))) (.fork (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 97318390292645) (leaf 130304007577771))) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 130303739125901)))) (.fork (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 61026184060943) (leaf 91277957943850287122169870))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524510375) (.fork (leaf 131404458762415) (leaf 131403384971431))) (.fork (leaf 8781505959783715651726) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62125695688721) (leaf 62126769446929))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833297) (leaf 8855301943827497287824))))) (.fork (.fork (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 101716973625493) (leaf 6936804533563976614036)))) (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002857884217955877012))) (.fork (leaf 9002857885867424645268) (.fork (leaf 105015777091751) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 136901614297241) (leaf 9150449853405299277976))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 138001528610971) (leaf 7010609527555859234970))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 35738222026805)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 1564735))) (.fork (leaf 35738356244511) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 69823216607263) (leaf 105015911309487))) (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935)))) (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 35738221944865)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 117111747322053)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 6912925767))) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 57730333745223))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933166964745) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (leaf 128107132035271) (.fork (leaf 128107668906183) (leaf 74)))) (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (leaf 59929625469003) (.fork (leaf 114912724082885) (leaf 121510062301387)))) (.fork (.fork (leaf 130306155323595) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 1712209))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (leaf 132506252353737) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (leaf 8265082710607389065360) (.fork (leaf 133605092925651) (leaf 133604958691475))) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 122609976533143)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526426865689) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 123709622509781) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843141784) (leaf 52233044189259))) (.fork (leaf 51133398212635) (.fork (leaf 67626341195851) (leaf 122610379350219)))) (.fork (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (leaf 123709890928797))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 9371954918371161194702)))) (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (leaf 53332690051105))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690018337) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192))) (.fork (leaf 123710025212121) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)))) (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))) (.fork (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 1908841) (leaf 66527500755045))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 132506789404901))) (.fork (leaf 136904835916005) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (leaf 8855486620552901755048) (.fork (leaf 9150666052579047833768) (leaf 61030211084363))))) (.fork (.fork (.fork (leaf 59930564976683) (.fork (leaf 131407546245323) (leaf 138004616011979))) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419)))) (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 68727060930637) (leaf 68726792429645))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 140203907735783) (leaf 140203907735727))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946225))) (.fork (leaf 62129856913457) (.fork (leaf 62129856716849) (leaf 62129722695729))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679219))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896947) (leaf 8255332435))) (.fork (leaf 8255332403) (.fork (leaf 7718199347) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (leaf 9298276040562678857908) (.fork (leaf 69827109511283) (leaf 69826975260775)))) (.fork (.fork (leaf 69826975260759) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920))) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448))))) (.fork (.fork (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857147))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3326221) (leaf 3457297))) (.fork (leaf 3326229) (.fork (leaf 3522841) (leaf 3277083)))) (.fork (.fork (leaf 3359007) (.fork (leaf 3522847) (leaf 3326251))) (.fork (leaf 3359023) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (leaf 3391803) (.fork (leaf 3350935) (leaf 3375425))) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))) (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3195211) (leaf 3244363))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667))) (.fork (leaf 3391829) (.fork (leaf 3490133) (leaf 3277149)))) (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151))) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3440993))))) (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3309933))) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935)))) (.fork (.fork (leaf 3375473) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (leaf 3539321) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (leaf 67) (.fork (leaf 195) (leaf 90119)))) (.fork (.fork (leaf 1138823) (.fork (leaf 9664782352) (leaf 10604306462))) (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11678048302) (leaf 12080701492))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12886007872) (.fork (leaf 16644104312) (leaf 16912539772))) (.fork (leaf 17046757502) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070))) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 105562780467216))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 86871619387416) (leaf 92369177608216))) (.fork (leaf 95667712540696) (.fork (leaf 105563317338136) (leaf 116558433779736)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (leaf 139648178307096) (.fork (leaf 92369580261406) (leaf 94568603549726))))) (.fork (.fork (.fork (leaf 95668115193886) (.fork (leaf 105563719991326) (leaf 116558836432926))) (.fork (leaf 123155906297886) (.fork (leaf 131951999451166) (leaf 136350046027806)))) (.fork (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 105564391079976) (leaf 11274936360))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 105564659515436))) (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 138550008840236))))) (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 116559910174766))) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 105565196386356))) (.fork (.fork (leaf 116560312827956) (leaf 131953475846196)) (.fork (leaf 139650057355316) (leaf 12885549120))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616))) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 139650862661696) (.fork (leaf 17046683727) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 139652204838996) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)),⟨(m.upC 13 1 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 22 0 [23, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [30, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨(m.sepC 41 (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨(m.bitC 9 5 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 1 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨(m.pairC 31 0 55 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81367350284298,327691245096972,433244361363469,327692318838798,433245435105295,362878838411280,433247582588945,50583172648978,59379265671187,464033908625429,340889143185430,94567933251607,376077273894936,499222576205849,376077810765850,27651706907,57720213533,62015180830,53959954463,62015639584,57718050849,62013018146,195732665831461,459649822396454,512428528144424,512430675628073,398961164933269543421546539,63089053740,55033827373,63089512494,63086891055,34536232497912903700529,204530908565554,239715280654387,239718501879860,459650896138293,486040249208886,521224621297719,486039175204920,521223547293753,450852653797434,521227842523195,486039173369916,521223545458749,25503961151,29798928449,32174977212080062009410,208931102888003,477245765029956,490439906529349,490439904563270,208932176760903,204533591281736,270505364787273,490441517404234,486042933760075,486042931925068,490440978436173,34536448719079703908430,244119770468431,543221297156176,512434432610385,525628574109778,543222907768915,525628572143700,244120844341333,525630184984663,552018464051288,521231599505497,525629647851610,525629646016603,33021399133,31945494624,33020285025,33019236450,22281818211,66311589988,67385331813,65774129254,65773604967,65772556392,67385397353,66311000170,66310475883,67384741997,67384217710,67383169135,60941766768,302267762492004626020765809,274910391472242,266113224183923,266113223659636,266113222611061,274909317206134,274909316681847,274909315633272,257312835670137,257312834621562,257308539654267,556419732115580,547622564827261,547622564302974,547622563254399,556418657849472,556418657325185,556418656276610,538822176313475,538822175264900,538817880297605,279308438048902,279307900653703,279307900129416,547623101763721,547623101239434,547623100190859,560817241297036,560817240772749,560817239724174,543220758712463,543216463745168,279309511921809,274910928015506,274910927491219,274910926442644,279308974526613,279308974002326,556420268658839,556420268134552,556420267085977,560818313597083,552017925607580,552013630640285,30507002302834934255472677865918624,3723878398533908715133967536290,275659881476161254932615331,290175846595386507745562788,295012731564574974149791910,2525699939344351588941450088616,2476109802223759511185823535275,25962752021863695240977312612389039,23909610725211147210930,36780085428,38390698166,40538181816,44833149114,3490025660,7248122046,37853958336,38390829250,41612054724,45907022022,129756600832199,116561923903688,116561923379401,402469848453322,411265941475531,398071264547020,398071264022733,411266478346446,402469311058127,402469310533840,411265404080337,411265403556050,33650536567599693697235,33945864629959086248149,472847183614166,468448598134999,472846644646104,481642737668313,508035851194586,516831944216795,503637265715420,25962752060549764190503219527389406,2525699939344351588937154498783,2525699939344351588937154597088,111947714786,111947911397,110876397798,139587144321126226558567657786004550357399794487528,461828554846805744978694378,461828554846755158853521644,494455678061052546466844910,116243075315,301056917940763964056211701,461828554846805749273661687,102286266621,113023684862,297423793991242605182685440,308311653576219430940381442,28042366043830084112644,102284431621,3773395991840173693419877044486,696981374102783336584288512231770890440967,267197401387339808018534669,308304126367774272855937294,27747218134252147839248,2535609513438380717716632736017,37783417958417406103827,3783299521305122794240196153620,309522645683378482124132632,3723877189608053071708579172637,70456386216624327301416111297609928991,461828407236833154376339746,309522645521242297663721769,10304702164991478401066422056653098,111948763435,301056475002715806500065582,309522645683343297752043823,10304702166201142054406405964435763,20771653702081897369456455469699386,37783526058004213338428,111950074173,37634727005355653271873,301050276302176920407773506,284125610047548079492993349,3723878399419406515654096589126,308303240906033340366393672,3179184781248341435960600039755,2079960525695456527984223686988,302259054529800367040696653,2535609513438380752900200042831,34536232493505190302033,36749283289814641971543,302259202175839138057359705,309521760131528172617109851,696981374102783336584288512231770889916765,37192671561568915329375,3763492480381408740881655828832,37192960000856571285859,37488324078818037895528,309522645611314291016175977,37193104116044647141742,3733781915305984538622387294575,85080896432399607344424866670119424369,3793203039553154298817187156338,70456386216624323759461067773664432502,309521760131547963826409847,372358007887384040822149497,43204940494870398008804077117526118779,115170382204,461828554846790351815905662,30992789678531565876414272769593728,30992789678531565930457468298039681,30830520495764186554687255288385923,30506011840789780536677421982454148,4129908215306549972306515071365,101210689928,479958604479581744309408138,70457359891139638563532955323616924045,86177714575,696975387951878086046353748768250269405584,30830520495764186410572067213316498,23204007592447390939370032240038292,696982703574227489305465605738508566008213,302259497341767518455140758,2535607095586705433272448356759,3783299521304960605267365433753,455783925748717205942374811,114097164700,3733780710070000138491606798749,195868859424670205243167137,303466651661380148934578594,3723877189608053071699988222371,3723878398533908688737902825893,3763492480676610742045980365222,3773381488715303467134850044329,5709671416650001142840271284790201343992959404,25962752021863695313052498836361645,102821302702,696982703330828645146361929322973008728498,30506011840789780536712618435154356,3179184782133911252293593731509,2079965361398698948907810525622,33650104151658132509112,114094019001,309522350517430315079471546,110873252283,295005647186089369313841596,2476107384224474260752938897853,302259202175810550217937343,28558900526089675536221329599467968,461828554846790343225610689,372366714822651027402133954,3733781910583041515824864039363,2535607095586795566837647446469,309522350535497500080345543,305895129976429694563029449,34831632655246777520587,3050424501049698372594478256589,2466271563903663596975080739278,696981374102783355927101626065837685215696,83086648750900355681845256572353122770,1128479496345554286223079616715050043913332493350736348,84415795448678549124482310457865507294,3723878399124258614864468775393,9317956058027188911068416241286539404453251273538647953897,32470161148251430588907,454574999821002989960434158,3783299521304906568672933286385,26043881735241000870702729293337080,85080896283817780883480220993607143929,30992789678531565930450872033055226,3793203040733890052314860622331,116241961468,26043881735240558347007742719267325,2436495720228595412469614744062,195869302092475982110724607]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 59296719276791144010862548066408606493952169077905548127410376389657843319799434857142123094054363174993872023456452352064840576211259455984192859465082906372319721470234935524161919012466648021287392847521780678650973209606383944935110639665852804899470623774904487790274731587158478375990235583543083248611001985212388069225789580127165142502031632928126809121650653408071361695285026294530183390600621439799548566733787057932773834904200870249665870056409991144496110514548841438486202542486835477644172382975229254400776026566651851706256835244275037440933122981992869197610125341011301107513155150672358029696596479278677911485966713328055171918924953329955812913662585342390538287615225789923900302368681106052157495269565939579567950198540965476907023412715417716272127655831311683517255208931884058707068746120748051698570168682688304207953480922041543720399016635699071940358261003954590045328248578015938919830485853247210338841814981503107682416253945488298784528332586335866479538859014019541318983262957602881603904035936646569200422090907895064501641855987937759891820550221219348918387512530293636880715584641254136308097353516304803302973404180450443765977607050879681833242200880672310044786847896166664362570465445514424417589577059833131838087860340285922534709351827559774167710975835843741614372867075863338445519399356662211237729116248702115080322754403840420185154461365364190161568053566321061816741548866574860205005913706490487168792930846433066272349331708299354573292172076908901781806580576605919712202581550010786386626589850060359843964187268273475470605657463572137187957425482900559281518411630067764828812548987029403939537382617520171135176847347220930062151752475240190107897426685290488359312637439684448214523867680855482702654088447898777637720722751000076986967651306948491928792493405586688007441381367437277655992001194058243611690989001146687733946386538119846129613040102691504759438700166276906216123452232285279596467297672452329815171323670889813426150681282032690647144695509975087634555830559460614545023941022809233975349249829294325066903006099971121957007887160940377682088680286711086829348946403677278439175646945233864123941817891243799722410876783470529541530108839169975689113297630033536449810774457524323866458337772392502274402133425077047382320131444339156806251000227887673421374734495572247123729278088264141968847149115687974387173186321564159682777900667359682254669620011900758425360389942453516809854544671707598768157238046503903086409964313056698596092578096447844201104907316544927084420972438161856730449357219616575306638506295798564963627552225918743814402226341889807071271248461307560693573920368180636044374440381097599432913020218034524087385551548287429155880946157253552325471763425062459213976649246499438236793032544759210925874068995663062556199225601785310033427590742985848906217978409435460638076428548224460390166774224649434095933093092071511951449572059085902006995920344573853529704090744485668814633858148901917112721010447000935402876375961601905911989131926625711051572003066602961686208938859538186125187568343034126903092729231467261769421558530555198531116885393623323833436517080847925946329964836802007610040572328885525592647269938845834919215169600201012385762806760416204570833557056910154347184082797396293512741611023436814706626495497530911528595461984522338371073352603685544743459199155037085732902339921111205353880667663030949443789137494667222222286245541314205864427087468029335513981960593787548642876223003590362406898135684670172973740205672894940119653534716234644740701792594810519148216299983195546345620234286597208479068767281034183201826422279929203303381250994553913251690411322554982775632762163602886221609903702713803752512137431947430139034247028506401292903399825419588955167246461827562941315292896602753212512283051424927180830424197837685933622791864467960352141174309026501433845230316144031503563044822112948814806187064917319420475055474421385672519544281760004869141929093359102222020386227268095433320164960202059114027978061638769302966475186169075220279707100365296750540244858006294105847128724871590486503705823900994363317042241199072388651727318937330566614800069659537372447799210181566784340994)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [23909826915584906826240,28337117550869238256130,20284846164662158320711406885868039,2476109802223759500190170059275,166172485690399667443894345174160052751,23909772878986988360210,32321614270791040504340,37191554706249824997910,3793203037191682791817545257497,32026394321216353145371,37486702611429177889309,459410703171527897864081951,295010370147117757173961248,33060384698677232177698,5709671416650001142840272022768066078206071331,2466254643221563339705142219300,2515763782460643896209788113446,2515764992124333273787344884263,2515784337298918592861938389544,2515783127635229215284381618729,2377133843235266624495679705642,278084522940468074709783083,2377115705658155273129506902572,2218658173032152630233998299693,2466258271770738309985568297518,2515764992124405432539136922159,2218641246004390487587191788080,170161387127454899856350316260863775281,3763492480381408751883483222579,33945143970446965805620,29517817271173190390325,31583672463447323906614,29517817253581004345911,308303831273912288226480698,302259202175839138057458235,442483380261475680100225596,324003336069812544786797117,423138205676134613663027774,308303831273901293110202943,308303831273901288814711360,253902021276796855387787841,3763491271455336935668464652868,30506011840789780194313689543512645,3763491271455481050856539722310,3783298311641415378067088446023,8600633083084024328786146398638664,696981374102595161235098419262847787504201,493257378863210619048628810,475123491568991181428036172,484794898125908214825685582,489630601404366731524510288,109798920785,109799182930,282920816586794549789332051,282920816586794547641848404,282920816586794543883752021,282920816586794551936815702,282920816586794546031235671,282920816586794546568106584,282920816586801150348759641,282920816586794544420622938,2317687329479129066854140875355,2377127796244516922344565117533,2456355958758781259940256551518,2495970040015913428738102268511,2317687329479453326032143389280,2317687329479093038056585040481,30255578934535570723426,34682797512225863111267,25680894517037350785638,25680894486251025207913,305886274800611398999708266,1257898213499720155471990952556,3179184781248341367782288167534,1723415658132555312354313900660,24795342688717003559546,2317670402008789161868189241986,3169321156518168458377012187779,249913038346299138246847887147439755910,156867889997223168094090578797234754184,2476164203885642158507327033993,2179039251643550627919248626314,2337458099824385558176601313934,264782796933714012697236112,2179001772729533281170834887315,696981374102783355927101626065837685740180,1274163412085754137366683136715713838060184,9813362470711518444406053105688374265420976795,31583672470044662272671,10705599157034764189000075640552232148236767909,2436545287220307378776486646438,2387020430027524740010880668327,28337567983399742739113,14604998901909533245199189707854508,1852175931837223747287237530287,37191933081186291552945,309522349868830605951537843,163513705180270131314024230653755331252,17769470778161000238398614088028854,2079965362136568718453262357175,36306615475246240862905,286549955535124646797251259,37783490024808610927293,84415876746671972927903343151751664318,309522350535433726526886591,2347400308421443552718617187008,304674690433802034132423362,37783526057994817868483,2832520458062155433599218324183,4040787420632753455921579234009,2228552013379490587304383484634,287759176754973586400645943,287759176754980183470412600,3451287888354842043428041467545081831577400461406657394818189393630043,4107742508908417884,18662045389796671148174191923303261,2218658173031323945910450525022,696982703249649489134168797521465664574305,37045314008291889779555,2238421686427551918456736682852,2228558065830944903022669632360,86238409954104283012445623675232443340459156444009,2337507670653596706381431477099,85080409585200949090504828480282989428,309522645467177110828192630,2535592586705838493869463311225,5709682307679990442941291343284903423822795653,1350403942564537833399225782042702287704966,1747775317402372344328459111946112991105933,5709682307680071592390374684877676746204812175,259945322155253498645156761,604413934853521054189001693485418028405661,593522905270057345984512122461195089154979,51428246190622977954391070632232959582630998066704565650002916,164178806342230369147496859491783414758,144902403650779691568502618205111718892,15172906370813698856760166757700591,8478209038027279139058082497706883127600491181894441032867511445831602669907530344054334464201727]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2227855568898278582057664157726124131950994777702771881508149457332428581937017471381802688143233219460865788823863383767111698048941450493359068700837226083551118362978900101128726342805168512296061496057736720272443957573244245583871276998656991847915245623996369715184777935184117226094705432859148397414461491400485326499107533497315430162029014459208426379433994701623522386797793949168396508979486363063756860521833757700766905585272435256069968975767987268277730277156532672646639278986991442849955751550190523395408669527157663913382393419501097288394729959548410968583033636768796140192512197630579814641278306577078829117140042826166468240045719117048259377400321356468820182871870479107454221958752829660803781913669125680404061322872291253816998422570925775299653651381749513991997996643460977337348351864069445447533675795102992624709907033083266178760264992539473950915503906413938506790429207038128060535361264337586736170403307344521325968132047861262808303643311887798964807501763862084882888850517752561935238065262467148587985533448507798570227541704291522375568738362912004007676002039695143237548324205734009465724118279684677110368317110182011986973013376015422337609514165505388647953590086332894635602231056562175414619428893128271204650798548291213708018391827043664554168029829324603607726015819148440312494773444777108109886996028284236764331096292204012614259834328447693071967622959944300394621926918068557036595863923047976876468614739629917286623347051389188024805400566778897241758390550911191315286135776185757904084069859923805293288024138525372071877594998395855110794139738940891067154992766141376944385785548479559836109146664370318143321211070257506003087477403136006620786509371032135646112827828756416294344284108689420302109467365467717698022325920455874573356885791832235208026683259605787106929136324485596697964107903838412047127242377168625742080798233637744689417664435507859043946361884063409521987632675675702068810928763915395447976255200125228990608152073666774027735418050950585313786174499009288249386090609147996464149602250650366197792883453593737953790381334766259505829686428558937206465385144138060291894091807436081271743864400496277835056172063485992384093636837012502000047709671906576941736716368913291756284672792431687102585913058615166736917465065418219615491785554477895444058613631179686934253787275554180224709662933805464538383861951461032717456015097659946748316609317597570691644326974261486614081034969522840148482883978072847277431876366541193538565579165828758978269907613469531201325068893441149664334826543851797819211373930435298826392286840498059298551158500450825040171196093262705341619853459418612483059219872566868966136100793649768997418006192054906351152450853091689450144991897487070741291290129126341009168947690300653218541836024815444759144043760133181300930732788641178289382489136379701546796768311271512177974306550977160031983131180128437162701583431434319183705782397188169552410099275572589525502701168731036615210087268008064030973822712758597655764213148319305920381340751875804514992492134104185605498596580152344382540509189372648483918460851495657390166865514420837692315745282364606368853110771623612521442329180639063730315398518052180690256802137979702320832573908784619791931042958765906136437357105417474102884881045687396303042822128890797380661643583561855249770118418496274326718282998352186860)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [298634195532335740548813904,696982703574217583366856150860193460917476,32322082735325394736421,3451287888354842043428041467610418705050208849459035936885829719561627,10225193418219527299371861103900852836386578946086748231088,28042438110221288936882,214004663324583528757728693,290166990302589735440487864,1361289658887129437629985866436478412002748,25962752079892577412441265270199742,1862070986719092325309359887808,31879811277092125316546,2218641245414040634032957691331,19230042004891512724051655501551044,264782796933714014039348678,461828554846816746537981384,1393965405119936693077053500644861850949067,30992789678531565876414268742538700,691536856231969060364920366684918390986191,2515764992124459475734665369040,227305653569584767202923985,1782836780018253565551082477010,2228556853214911784722152953299,167500902667128020416826783050263827926,461828407020607583086941655,2535607095439077382511394199000,4050661917871631396599383659994,3050424501049698372587767829979,18243686561005654557808087485114705637470836192,388084079850297963568535009,84415795567535305761764876140239885796,309521759915285021760067046,20528116209849976061403708368623080,20528116214689959416857079166801386,2278081712621087464774601807339,2466267943767591037377671599597,23204334450932379557535878146889199,696982703330798934589699265315005591983600,2535607095586705468456820970993,35273309543754053522930,257528946742000473762338292,303470489178662211870266870,135596509794256877749766121605765010935,1023693656958577940088492220387077054010872,1023693656958577937670197859300049675359737,309522350535433719815771642,3723877189608053051911195858428,309520579431856254428026366,2227012519653604516969650643044061765899775]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 65893062954567641983595355705860986312870706022256509540920561433029672417328573465099909527184518372500182150678370337810006841027314791409133523703251132257262599197051105375128407022642800968427348867386611792064968581088153265657124207284834015927708981045790477125223780189170412241329813543936631628802699300071955654459452190630956276527624066099999809167373710576118430232873508500433827261838072572826856152209793539215352416616136499101642829831981289365904587031527556032918037528920646711692488669739266835623306812311794647194079329465134430900238073748746800580173211710435789482694862891068023893746348845371720183155223355418304137948026421652428666935746123774788392484107120528745671736687059513196550528319397098216867312507139956308187196282379133049551898696292740449631929595470069937090509854945538074694404130057565177100201057498239988935320703455400883139549658710297250711225882886848488389126315039241226462733569039501028215369698526020891045577830853321743754108481688948351055329337864550435972050643912695701298404526752117029847262818492206456374097782623603327099842500319515121826711916791236145752965310780426235646012592563682915723265509039587833641863065499212874879619509625663185571897487044458658167820867547942319436538740273528398967868621105680601425224465687726646111662886304359847085680622475899024262427676207225296123175528280842470382097487824776641996512562080360819594431787007432736759681789744478713043507683085712517029300147184395617936853796530642593883715036475012020388675808324896284311519449804131855482982314106420886661171102251626423474996492984560577365393677789914436513976643823059516430616000186200552391394817584370130818265406502663829734975114949921509266059791466958020235170824703984009381419698169476845618996560215474932845075396898074387971369134619643547026984427224945384476025942176834137299731887929686392480444721131503661899133287318546014266438764020791678443501106104912943320019516555270691337752488989353039919749046748727617132284509741905643038016564024113301985705658920863527688555866473085472054027344759869889759013960960420379569012789062373503971932070329091745812167393351189480570057805009364580421683905108365124047047081797365778817484622096189697444632466215223431429701840581212098942671793254940912495481142371901470140088251917668613611550084049159474471268518914634731282772900946217569428369865738522555274599588447644043991166102801939955571483651366006222589289244190378516291254312496015350897013755553777827992538140103425746595732513748611055080995700108552867570139481811101167000931372383520691889263976472496440838528615101402901194863405952219935476923442976929888998123044395911728053839871607106938398101145231668122365237309541148967924974243797732705945270469776263569540188561473548291361980905458176512933624241042105092629850686692593081618850333201270775891553678532996058287331230347795108465197132299345224933314146983088865688358549316644406214540317472155010183410016304148750919010062056217660207910142741484)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37634781048553328580096,36749337333015270102529,369472147035652,170161711735163211439886776132865103367,1663987281658921707677504771593,10304702164991035805212681543063056,17039446328262478808116511819330506884757198358,4120019202840080170391631828503,20771713134087214659384079620970011,37635789863667294770719,36306507388855183971873,309521760131563365848552994,297423794045288006176937507,2466271568626570575564973413924,244588336937372382973137612716209870373,25680714304861597832743,1393964742047164214571864809620922657150512,309522350373304133230171697,11419359132290116688252394431027382450455320121,84415795567531677508404396564602951227,2337458099824475636768634410556,305893063778893483495560766,218841106670827709916255807,2228552016921805903403476588097,295005647204103770776639042,17687925161664587275744380991051332,74445774203715786664649797383481398854,284125314881608709078586951,1187040492330027617438443118701383926421064,9813351581010432760213386237824565919777822282,264782501767774641478080076,2268154009510857614275298367054,307104349142302925967627855,2525695103493445145635467236944,1355847134777367443422545482879348780570193,226094366260204621716723283,10705468509877409109915682845961099943295063638,2317695794468569520117130729050,276871759855834540557342299,33797822254624552359517,295005647150023189973276255,36602663981589582616161,30506001937269170547213320898516578,37487243005998113789540,51024991294306019875361812274575579102110586104229538315409035,2386996253282290156061313078925,308303831273912289031689871,308303831273912283393791635,290177469963011560450561860,20771713132869729046107292707887044,11419370021325858296950645169585078188106848239,20690424963175954915646188059990005,33945143977044304173046,20690424963175954915652788619515899,93181881026587800012873052873786895639957403441149,10437973916328357036327078748119024874904885247]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2151014857002796765623693246217045890002504520454247716237313617640567044632723012119408298470301857768529311491739135844334819080255538776204438477369178036172342175571630909680316370363919990340939746784507457704991827033036702642831499864476714754773116026089533790606552631560528100438219959093393747951987906938173151893180130849598686809917387749312937152963447936201630216355148682661720396420162933190804740480990644303700312138382574277032877657994612276967104621466490705654093545952437066038815962653103950036983428082023893180369818707119408762518557333901570135891221276205487323046112394765275522555738968953736964941660185703060993827424415391516881680014640891846292044269330446699622722157108174339658837180437361418613793959244499114316494046381016205901318703174225723742515631034719891098286549226684029054428491077713500110752972916081160750786435990330381384429775630795207779329559045816774248149366859340693911892133565993921159632128747846578674509260060702256988390972657428828012174399319328925346675541568992837657718897286587593092215402785270665499380565174331481358186785000100712189942047939864761339372909002024990347358911792535928628964441267074168949573604423433250671850290745967309708088310777622476529187602141351490307692602277788276879170538006186030037244770767861319326630643027379490855266357253914705001708092314018697997108414555194680110054202125519567288875972962221727485084051924551534285549364088349651756066586542561162076147878651372348552703833548014736981022533330898868804100577748093676210647221930527809528773974783346170569493582079602605557353561216295301350720561180846713643998982025712993053310126494590256565915936402754202571714120803744552172384253610818657726368117485764267642806990761594377928298128427744985903891573479707359063175478132051916152090542111898349677280006170572423108192532349011627516410244657909546643993761294536562062997874765047167678383727654180587217132025952036622159145816408845969222755803487214785831349224902797877743466631379196865805957697392373256610225427898102252133796428739798076079206935889863880198290601576271528267920048185924479236236024395754998287779873927470520259952425069129902144205389447377026946209286462759113708660728155433365733442053191924026161949926941186161803501140750933296409026871801586342794720872159583269226077086103794035141285836640029641611663242078635051310605417947023917927597860744159875415096824703154907046764384563569845773787223719043862201954223106900559930348283503399867340629252468630418806025476466984635402420055526042786687528596226381839848077274060078405738186362557523834716265462183818410729840176948692206676822822670940674271056427864697677546215514262850071325375763071007167747337825092861922375864840517441258360131605809199363206476463011536067740692137252599766400208314382582538690663479304311235970950040652649689951140858150871399205661189689164000382575736297898020686152793263504228316440119131801070855948788870169805003428987249593031222451947409375468322506958716853308134)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11419370059208856176820748433489953272844523569,170161873895337137517181594064947255421,11419370021325858296950645170089516530744432838,37488324131611509561550,226095547032158442370635983,4594082886394812624,37783417958408547637457,35126834603619243170002,309522349994931395518699731,1663987280330666062377869646036,37634745028553745963221,272039746358481350119561430,309522350535453511024810199,309522645611327484350404824,2169124850849731419436969728217,3783298311641415384663353432282,165508034338067274143306388834926991579,1393956765868269497014168944010554693130460,10304553583165017636569135665092829,421299791058940679129399593206186747018725642261554857765892266206,1197918894166263069152842245457553657174239,84415876746671973370733302711711668448,84416120006802767036113277992681085154,3179183572322485750752964516068,696981374102595161235098419262841076455658,2505820363166608626792581732588,37488324114002409986293,307103760846235939496827126,461847149182795861154797816,10304702164991035156725125017770233,35421207768704862427394,2505892903733876423708277283076,156867889997223168094144632988953221382,296213834703536110908840200,307102431437616368896448779,3783299521305050719057461844237,37783489987422799665425,2505873560772323853564369967384,309522350283243135798515993,165508034357877941549331317120837097754,142243623358559037671174720148808669469,383169560621908991149091840032848311675872798493055263,25962752096817538851017276697385248,309522350535468904187795745,2505877187107096868479346940196,155536227815159650196889953791322102054,203123447468130090729347368,2047287610133040995634280564431437151082795,302267613909159947168192824,37488252021223999969619,232139438260495027335862614,418007978230172640751946599684174959536891533301780712248461564247,11419359164856527252112268410601618470801250678,20528145879304637138533734583376288,27941504793792737235345182320861621368588241123224539307545456480494033355,766340218976015458681873409120281763867270710968982003,7847032729453533069947170818610820992260121967387372132856,757338464927082114088074704002499812242724735052683775]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2787852217588201669811146177438337081484331636688654133097173559773530236956407311929088774437091952246504593308179192483304909701080996146032866363579354205347597825630635217013927983598572497000295089004330122188302719800585064504593972535800463927028840089506741530399542143271470699867275960939798944350059572027316889082037428169552590970943460385141975744907685136962740551666997185467382537698904277444691319508895738023295576223916404869156665908702953298880704215929265917528247987672095098476390976193394721118960367512174925412276412329891887373861400682832371917817282425251096720104149150528189208105853582613975275223716795841846443826688513855135523689365864081659500243132523372511037048117933490512650775784279588479424648734436338432799450288352565560421651062436866168151081841108752839223812629936510331879561365417256930957514439974566091704477948768415414428024026034601624263605514645867981614807589414690246602378696345459648442589284407255425174741281283657202143387241672625380491304194145631793877539272323986017775107932535844856592582389649225157163084909917700255585685720615464506390078369974838877546858278205732130120539141554298396733157662814776702266503546121933926919641579755651004422095714352652070612095689870455988400376496340201943563477417071285018782369924219971789081551522682363144361295422563093421145926442927067226977197718058548795242151674022809024279159888170062187900131886290336936675477850669088660118337654970540086476435962639158765171856987982714783812261798614210282691487729225868717274970148876616216550174495625439737073524011142887420419010548231654900251348223581932823020616561521995345807604808906144637557465918079700587372668212590137988020344593270646007301794535869526542764536875748994621397793795417783606078286528093548707987409367679415838289704171389686070193007214430063436648746620896599747672220026175260491169667464525616462713401401660235579645612360581570184878847879964050451024102835828943131356964500821771636348552239634743272135374721567775237611987936574679490415830130516023572313758554961442066604012591578692226891463729221273664501928618256445562201255856917773169986610117765645629550533885728967476855397371304468420961486070159647783025446811157598817145999644366559471642685515521223071154207139007330014464864804255241849192748629458599506070086567995290192121816673830842325230227887870826887949110231848015736498490097337302190949491236755494631208683469494361595341290086394036665089263323174484698981077281239806951737577513304409547361937584338415413447794650253190437551318779556425845840795881216857846631990064967016346044582079068636020060683796184953682086398051435708086759831076649502309992147683786521469857606346297583067352591526501493479585638599127444852788234478192339808320083674991513806857915653721366975569970083914774155491452073496432186171989572147584210733919806552799193982977346379692333673530751864014601690428804071022242205960867871005083647056669335917554294463641258513960539716427280758675098381033193648996429103884188738443795436825062988513901822103313054319892)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1852161422218433069928047450625,253902021745186611139287615,37487243104964090764037,290167877601823504884570886,23319422911065019685640,163512407106055497606972960848680131337,93547390011720637046127125136753144807592251628403,2535592584787088904016773520244,5709682301697571530745411503067556399972752246,696982702843971547809843369277776825293689,74445774203719413442108641271005518720,169491823686778277580633139152470416261,85080734143383198392956350007671036807,296214573077765996479421322,11419370053891944193681084941964821214063238038,6032620893468080045755205312399306941917209204108198943642,92815345738944633527722115046566898127059174038430,309521760167611957567560608,10973186357906720902171249620078038520501115809,766340221473720699653724756515263371937344419169311650,2228539928253725423486414691236,2347411190672011276258861390757,291384329783294536016403370,51428050040172485195369279862255937952424446957100432388004780,166838235523039387763835508649670712238,2179001772729515266772325407663,1862055270388235384555915582387,2337458099824367543776212196277,302259202175839142352952246,309521759915375181712628664,1225141483520037187478126900453588296014777,11419027014041464830139010967661412998477781946,30587141411496276097637285905603515,203120790380200595991829439,3783299521305122741461758974913,17039772999334722879350224727990971728993459138,2466271568626570575566047321027,2198811232685460106325825199045,295010370147117773816503239,4040839403409636916887861599176,4011128842466787790290282617801,3892286598695391283899966692298,33102556415704730955210029360487371,18243686595566799392792119281109381603924319180,914749458669699214114196137807873013062605,33183686025096262285889276093864910,18243686595566799798841288312948624033281416144,914749459643373729428114477731924622384081,4119731183408131160258385900820063933878846633236068768722,7493741914255329007830958923515170754182454228,56377825827973983312853,295005647258153567938288598,218841106670827722264288216,308312980876996044913449945,25962752096824622490822376517245915,84415795567515961177601501204367514588,30506001937269465911271490350521309,1257883702847407272653900192734,162184315222353895374032518914072779743,4248764971648702724182182468576,766317930897634753646581988051972277691378407600036833,10527225892466241753039690533252893543773772776,696981374102753636903678039636835883817961,2337507670653596706383847398378,308303831273912283930991595,730416145228275124915179993353088064279903114630536178,227305063381841007807863795,401551325915105674816801122158317712846749457396325615542243433461,36749301304219057396726,15416453767772203485967539201743866,209168962190062738281339899,15254224201503047365846430148467708,947457774964240780206393983595035248303103]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 285334452484056071674822343340146497106947035488332078278131386435418129055498943305677764906033968383511228794374918639924466766824156585865633785073116519744639657919631690311329322955552598113517705708578674945431317490168958876565076633537027889443085251537867904394914183860026633094185360304544237750807258619800336509129050935610886445298910212650450112981973037981882966936179283453897725672840364719763933697565561671742872031361390094230676034970061083691203720283140682044693399129875390479409653732988382569827401198823463072930389877375994511120854409187741673536024900764001073672432128826746432159337974756631084178548465907448004138570486992695491893139317655604424462786095754823970103404123181621756421540591969656787025092395651341983912753472416629293576320827293036214257427193875507568336139054838150218298382522703669837730237183504863896606432066282228589231970237818076133028237863256105146208930777725419354720794494959721226756291535090081835372964230955792120585408187441280306553173624205549383515654375082560060815516723022530527360375679963174349169634979705248155586895124070461238720978879066734707606944513184709603166946020062295272602090367870844252262508059192557884573282057706907044234057232967095285637232401230171479400593697430178340921860027900118071045686016848094763825628916889279338380459489155741421104676188806206180874368305227546115500760559495280922323896586203097450550540142009386498169890982328361314352764566946547473770555194230248844667696180962077495140012752671240860058340412382833110412194842371034703498076373425832612789055455842934045479655870536818889061411878669068296817049004466550375427093870316029855065144163449610931655552155378789479301873355721003340557546332065825831111121473129348072096843388029173033561600717194001913180058957980916026159874829267549581900252267976883745644775486096732153565513375124802337805332890052172513412379169608665076923392493333346194431276744167596072013946054017709566064321163564891860416932793520476653511234068011125268673927877093810524518645964354534875365799063842604617948773168955940157233574827975531237564737357965063714784133232651429955182047151609334279122580747479611127519409342988624797466226505908716412464163712965807283794288102768795952790081595213277175196234170891027107262286472438909181726625927852468843029713943276689559447062313277341445128083415502163760436738380456400273001335103969653922220277860413517951335138534740055869644958373223028901652254755282769245091785007396316113092644562512741896094982101930641929657946417426104779246220917759766110648028643226415655179765952216676725747356887252445079913867637830612850700771055041412697362837973644354329294239046869614994765228139752926086974123935022428628126446685454401160668040930092494841062653265901010367913858678607562191999930693007280908280749608884371326969976813825878153083975894878452938194524463036515786527183162526103525740667272548334772270475653217682223724508140556994976879905536826039145646781832691154100717136044408430789090237603740607134535039182667538188432185238957683335343970110486636703732376979066190240134991176)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [301050276284162521898294383,2337507670653596726175056698684,252573441568105699873661650736127024459,2436554964677522463775326412211,2535592584787088897419703754164,2337507665930563710560560651702,766334007594056802344471043459743015028348005733637559,18986563948293457484571278400822712,10526975427363412700744947517036521098002570681,921953237446683983492639817489986156980167635290496442,33207976850400554950075,264782354121709476276444604,17363723554511601278219570327592381,301054999191141112865398206,3723877189607710707967549283775,1257880076069948437562737532352,10304672454427731124352693495111105,10304702149267915897954249730956738,2227012523872751763698230002549306710760899,84415389889574636852173257515528232388,502896872974625385773728737751551676124745500197068229,736403917659438176521336197250978241394789821671808454,20771653702081896955120888212364743,276871759963927531099921865,2466261898843615275038140538315,61388109313499483281547761814523914308360536792524,155536227815159650639611811560351342032,155537363788557409153094645092172701137,157532098346906628035911611149226089940,51428246052920294532801200264125525332926419845142321416117747,421300393954946420827799024190664028878999625061283257823568076287]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1784048764071155750038244048310593185063508622390928257429579961647671340170993058769249521364335396756480080050409063245246398254570302721137117284042032468740469638190700965991935236599833123860639168822240601655922749726607591947271997986893856423318858893421518829870118705305246808834709277708002304370733647887199543681432176483261544524765675225393244928528797680227485609587979329759615880558403258101475701668895755127798474277302156720693171991962972401881682303966397038005960430345976007890130221275525298655182889757823940356810725517094544837352548903397905625593686213327138867796706617159151161094324597847957308689285011357748218565133896206894741467802970183580862432304132864561344140314511954741528240466160322167273335875845608772533821017909886611595101338160257055550911970211361139597986824234215314755852315818298458397869490460507333791745137465257173087660251802753446017573355423916758107247352494255931280958968922406396249518181737658410279953076757104570486883185125828168046625543394431918634506700596840650813519123243465240086713001984626757587491533613182757971723062073105502151874118267940301308465340351359896566095977596284269844683687701340434840138922093836411731725774396596162742990440185372364884254607341495138948873387635239725851502737959170918652986888586650681816935994282132247759614440231727916641162638242435666084237693525633581111255734277428260835380615794430647617190770975810480242541519863135957214158326321956701909932481467695639998473769464320273142969335843250669213064175438629954303966242891727060167027322334423668558512993497448948557247252441589753503187785912852188458865874832573163023943396137165039073129289161924042218380262844890932584720717684250609324296599289229377892096124313750034222749483552198475059722226386126637850840462323320232459471136371140097861000764329328250925320950862110727742506869897553231469158598047600578098812469296381028350193442477719619931619824167510411902050467153793842833800098580904877882760101424835835658270452759126288210667323128567331509124968887010493523588169292224939461257609595607271104133358980020196582947715739615481650424018552748746302279565604402410772723584212997012583833587688104349224688595117673429773953868696390681715972604226587355823036360015589332926378775674690790599068521243153335612104558562322148107601682179331517141718086842485635040340171664895556081959268891069048389363318830726140927634633791097053504569216204996903872563527094222548138240296295238621561497661408279047202186416590975846258994863078530829679269411506988998436897378713952507025085579868965531548876225718450678508271217033690674850594324255660442814059181645711656231901490562688193253492824669116539636330150663474834474331027265682195374455850195777553705384333260895292084914887486281553729903958126470174617185562021504624935338417532225700473570895787831918136642346629566675119777131193681692439320426425928761448373022852650082218039881075045816795959291889)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3783299521305122776650426031646,309522645683363088960822816,84416119897888222538150001747999333927,169491742517507646206013409467498241583,32026880723170248695344,170161873905240657831446588877329145406,37783526022810445782606,696982703330798934589404045295049274859124,10304702164988673973479291074092662,11419359132290116826919814342101918185464012407,37634745028553745440376,11419359132290116826919814342101918185464012409,169491823686778276842565162821280341626,11419027014041464830139011263403793328643513979,11419359132290116826919814342101918185464012415,20689919883639926498508397926948495,19148456733208446805330909457555090,19148456740462296943034234454679187,19148456740462296942981457896545940,19067346923597937600145199618858645,15254115247063554687426646894714518,19148456740462001723018684505792151,214005108244463998832221849,276868808088453382615080602,284125167019403718385999515,286540657421341749314592412,247854588273604686532320928,203122709346136952289894049,226094956790470441883147938,226094366440605892532772515,11419359132290116826919814342101918185464012452,203122709418212138513866405,11419359132290116826919814342101918185464012454,156864157726819159379129613761004183208,2227012523872900316502944248182297559080618,4050742922985383579820468281003,1023693656958528416440668339552639905963693,218840368746878614461750958,19067327115347054868698093550050993,152213238955315223087158707235792887474,18580549284859857500367934408892084,19878623499493859681550507875507894,156864157726811904643422107302521740983,156867484368849013069857356745461210811,156867484051891632757474265091821280956,157532098346906628035911600120823815869,20689919883639188628745449544883905,1388493635803380880063771487801190965845698,111663752279013596839953944164252065479,493266528736527943417994952,4040839406213956415430910549706,13630829150130953333196330930282187,111665456209411159274407334344532434641,111664239264854285348659116995899563730,111664320344970261942849468713617596115,61388733837823510565617931183775929344444240273109,61388778450205602554492560649246440999398040116951,18599736259657557118039846693925094977050549977,1257883702847407281449993215707,766325238584232816926961771819841795495866423385005788,111664239245047244425017193807754829534,19960010633063415109118804873715439,30505942512520507894598563736067825,124961225306280511819351192162299813624,169491823686778276842655289813031460601,3783299521305122719464814518011,170161792696418813031591399460154121985,218840368692960791444594435,33945864616756353703686,1143446733721359469023861845152952735046583772647792394,34536232493505190305549,1862087911828140880508190334741,218840368746979769531506455,170161873905240657831446588877329145631,1225141483520017378019646659084720492781350,291386101481397707200536366,213351479175094277213506707967919955759,5709682305021128614982271691762444252172263234,10750184327175280391401648229443309580473081669,7493747368075767204958772032486221415399268166,295005647258146966304595784,36749301304219056873290,37488252021240913502034,302259497341767511475593043,301056475146855187855187796,2525680601992122576211744661333,257525994920620128942169943,203123447504174285474504542,2317695794469416295806075674468,162181069709961241460253812218624483174,30830530399284500495442688662478695,124962604658721427829916800702248918888,1328622551500162959071196966726846528102255,766338759660052607719649245198102382525681051018469343,3763492480381408793662777597921,282921259470781905940783074,162181069680248260747105905517205397475,10304702164989707567612562447835109,124962280120352264670501140842629308390,155536957981905383280338681154336202730,1328611913863093763481911836276466195374062,1023693657202016370515589373648179215736817,152211859741574372413475268062614921210,83680692972907359653403014817182643985828638105599]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2652464901105073777475625981241291609110599459399586060025260639841025247642924069849672850558063377663354854890487986004509038044661179635755844808487687358493011758563352275032733891160863724984848031562164856853851145785071533804449730603081467209357872090249154522793415611746481147476843263669053465649080776537261711707219424021843171374561127764838783798409501903149074071247789838115885851291192897661114563403730104075906125805292064525911266501558616221208154232783673400037922546673109487249878449993558305071657474238685725395973459912809337146402652236335679551056184444539242796925178907782517782555262890176108111913462577812995019108116057411508282792274615056850804814965776031735618280286438002899482552998451945741130618278281875100427244537918415444958337637503753375718013651751695090969870927658460736367683928596260481957994344808927852879468846062557708291629555463961003904081604688320944261690696726788849754494351053650549763885323697334245380889850746871332255257001995939696191280998326277072937744577031728940319506758544294549923031112107667421421778468398203366080524741102235283567949788838686455018327835535687860877408611535144696532393425280804395394430864923606895569527943026567459879937454230546485793663287146110830530976449120196466499768632121384437095330930573544104363548007918465142710872191979614859839149149497078475862763009293805465371392441853559950559372877972697865263108901501579093676262892867850196146385198517880710288700606510098153474801220260691620053629567826666231370775143824822111710911465481499659811752412396688359563870679889323924775439783613476130084397618119041071961697159573327235021062730529701843065666453241456886422518324699768973945189094463715235258308377186949567348059900517039099775423873103414557131829923587612251608782095406129293932202708309758206984670748225451729445141051542445147553912657412030338667992562027673977386553878225819136313702829763568034514883454582974507753653493466056496139526307955783106042779577564085508261778138645443463223989140796164525712835894519558288998128512175095003256629338318355556613077414187273226111029533190215604270222638287308321096935456111200012694810473234472851984137767878240355347235995786586975886568858214338821310308557148351850476042662355671914899451705166618541942084181736525577050006307377903930448800558746572405938747793848291505597082773312142064341467224509651132774165983014254943340752208944472271638973427583981417229198653416701320773330346201586579211888492948641266533272176653233650834186390365571833083028240875404630914596782103276600633870695447295059211558007427032393444675184926758277212948580425017347971022268538886324713923372410449883104528099430648966900698581662790009107077458305203056100756878569929883664894784849695616840140756280932151058697496203127470593361578869953297246156515406508003135055595254749886188833530413715182910026923680155909162574431123622619445472713751023317380484668321575076440032538370341255009113870212031919664167566856918193134272970791940548327744281943443266870002726961738596517644657449191094134107754925096287461686401060205412522690832778838737708491529272984136044577621352259767150501822438081391711891634494530833435484965555819462816723607827032714596820237386507549836553361346802627822044443225925377447524596794730299012404185939222198636397746767292373299312647858946627529092183442850534945251248399162692472537625374184548594556115601713745305798088)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1246919555002927733956063189419450623598594,281713662087026933195382790,766338758946249089618397888319787614968384945885814796,210377887072750523273977872,286547593396996915873456148,1328618560003072688061276355232602759897110,281713514260802380607266840,628659079673799080498073293021325624758970891102920375375108218917,20203142048316287855844989022249003,10884048715314893733949463017086788677452177454,502905641984688963877002289896702949987432577534763057,10526997206099185090432429297826153314536136756,3723869935610359491758892261435,1393966071680768576272063909649393411956800,11419370021325858296950645170089356002046779633,11419027014041464830139010967697441795496747251,766317930897634753646581988051972572839263794669527284,5709682301696273456530777796160423772669616512,766317930897634753646581988108796956301586825201852883,766338392098968795053225604983327534675430780534268383,1274141479417987313995967982243080301715940,11419027014041464830139010967661412998477783525,1897367392490414755031156698437215633193676952269340459439603380694530094051631615]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 54683487070287509447509640193752381554802279183748207643188945073590505615947770013875459551935412956953831218496860555568323321360229450573316952424408366472287576688856621385523186615052139141585673759534189780139298878822210158576446102589404698558508214516538732592466279728494292990652340448343365503876881199326899335675557919914326336101738020923300807081729176432096120231449186400314268693517906958509127107391719517375590196778355494531278952821051644228451718802720511158172301764872505425032270054644035291148660735547858519384273395401465253346787638082528772101261938418226877655890874547828372959218793749189724405035891865727046584342173650058754198868224635262778740661486095125719036901511520535562467141274578771943887941002074425013447785379018409882831477555038939281702351175141801429397093853102135955211785629819700058803149211265361814790812213985288030957905613394494531971035872747721396539879776262167676377158477089296473128986970048150146225907177348701638137727508936909488065563019026856008402838216038029073787415741371205084034286936186008069589810983762380565058854962359042868631684708300969885899692986679335964013590192963425637466814868466061584929461041004134829731365763164059570123819317336281710764592783247803674755783093734048776595888295951208260501891855084292882838184181364234650373096667553124407703989387410550861653633129985983511916808016179224056365637533114105914763079605871150392570600500004981502117000714449373029269237243384795654442340044636294816849486636527285109117308162227113068295397455287414464656347181176789798415522234088808384051442238603817846778772881402860724711214075208259996177636047226117140925448118060486967829336057266572674676671464536817977547357055249744470343126096195282728572493663877479622797896572959070487742014845812603693618022673308165797221402168461566048906635102181746927718020661100051292845817116053506004207014511778305141092436699787415897621432708048824966367525012231995148769224259825396217408823304303678945726468031759023683240504815178667306941645338712756561630848018108760367302924999922504702414619541450785430298530370825986924142455057849512074535342918126577248225759272691565533605511410570238702921093551072819162139599573471751029336673569726066183564928236570279322065690035648888919324591679124996517821853232980191816779638084684473132880048632570521129530955991178667055756954527911263449964517904116359406784942779179583164825389196741954444711052705125380920622918714818018175363405003640985650873729005002944916426097126430608180720642349585873585553013616422435694383625630814973636306570942465504690915410317769381466787010106158470775482578237665583437147855206006111344301997350108167157261008923906423921805368118537206109746927009861820860239786973765205332654724630718427829752122969579876865854994162941734957039109600399006100511637170134043024553145544431876525843249716153968348086041210281465655318499844702182577003391184034096)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393924196049983499772828487113819276190641]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 434 s9 8704 (Replay.Compact.unpack 434 8704 39559134843591796042835705153411376060988680585211047184359829240340375804715501162615326394292886306954558701049514598128929902203435724057410999517445447039238401898609763512874334340238014442619550882949780165904252992256718373880785161925995972533848541037504854959723380024891470888999685693738854144246900993154300369114533057701235171511160225141866223370407119647759966942080722158652638759922423700962099291118981062861300744498416150841915946140008782396582249577623243649434141390518550963204926813522044146863426926624834748834444481334152006470795515889153310029505522157549804706893499445818460090784904747453493346415335829847152362062879478297890912034628389244791156777801715494646812077346581990280969422131871950136326454358151023298109244601033904560738646308545959245825469310347367060999606323358658130998062050678352165545273664357648633093519995907787344907953334200468926381134939859703131287902101271592575017362137709503294417053485895818687064427540197784872141751029387120839128233023750892259219596223721296011549059872827468691336627468088363532485773400342129792353570767322479030118961577033868903498597316626472300139948614105531377752508389396493399392019802628260135858666403276051239056134301042707974737612845668636878029021934859709917600289308327429941059035423583565989162881019901715824244519391743517390432608763094039794495022614969582722381000090100895994947065833183265164552757253548350328442946855512364691816112541601516489707207090280983858094703304639556333389848843444282108516560088987592894317615944978862449370405603826531560301751065460537891138506281125272528718236527208733082225819534479835558734157304289203263594313250818611138478163488201236085581174454237892103824953541339558730014559527084517108775621535289889857002350830755170015441970379230286803737821701304524818865413258724333477349920950675215517949466904618974376292350580907342357727136826657715801867395670189507158926167542215948486845908635497242018504701358398290743712079563233724912854897292663093442648886082065763737383209999145097441045414567182969774722539127375622124150241019467928804550557045281284736669367545565728205298367342266821860345686477256871763234886652804297469022044325398230126549318900425843894979225202328627006721364864850796994010210238217070082606543599979340496739596083086970004393514743652429722174030279622364079247563102785355509731363357721716535729818034919852272473808495364660069894071879291849676361472626430556418115453)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448825370421123910959756048409929434996545673934594375680 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 9137
  rw [show get s10 9137 = 115792089237316195430448825370421123910959756048409929434996545673934594375680 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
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
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430448825370421123910959756048409929434996545673934594375680 : Nat).testBit i → i=40 ∨ i=44 ∨ i=56 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448825370421123910959756048409929434996545673934594375680 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448825370421123910959756048409929434996545673934594375680 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448825370421123910959756048409929434996545673934594375680 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=56 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
