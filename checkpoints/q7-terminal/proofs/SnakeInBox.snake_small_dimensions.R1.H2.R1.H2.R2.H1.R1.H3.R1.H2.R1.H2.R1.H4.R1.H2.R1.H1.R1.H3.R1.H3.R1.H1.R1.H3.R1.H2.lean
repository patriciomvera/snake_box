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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 90718904295555)) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 7379454313395251101828)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 95118293082253) (leaf 95118293049477))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 25840603766799) (leaf 7600842271574514024582))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 7748434236364146507923)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 1237015)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 88520954929301)) (.fork (leaf 101715094462613) (leaf 119307280507029))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715631349911) (.fork (leaf 119307817394327) (leaf 119309428007063))) (.fork (.fork (leaf 119309428072601) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 102814874558611))) (.fork (.fork (leaf 120409073885339) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 120409073868947))))) (.fork (.fork (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)))) (.fork (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 122606218076311) (leaf 1318945))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 53330676293649))) (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 91820295217283)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 8412526037914533249156))))) (.fork (.fork (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 8633859947400709554314)))) (.fork (.fork (.fork (leaf 97318390292645) (leaf 130304007577771)) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (.fork (leaf 130303739125901) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 131404458762415) (leaf 131403384971431))) (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 132503030833297) (leaf 8855301943827497287824))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 101716973625493)))) (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 136901614297241) (leaf 9150449853405299277976)) (.fork (leaf 105015911211163) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 68723839311925) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 96718788228421268288176160) (leaf 117111747322053))) (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341)))) (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 198))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 128107132035271))) (.fork (.fork (leaf 128107668906183) (leaf 202)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 112713566560397))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 1712209)) (.fork (leaf 123709085556937) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (leaf 123709890928797)))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 69825498701855) (leaf 140202833862875))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 140202833862815) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (leaf 106390194929471084095471648)))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 133606166798563))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 8634112179769926238370) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 9003074083391570215076) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191)))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66528037642341) (leaf 132506789404901))) (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 132506789388489))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 8855486620552901755048))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707)))) (.fork (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930661) (leaf 132507057873069)) (.fork (leaf 130307900350637) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 1957999)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646))) (.fork (.fork (leaf 1974385) (leaf 62129856716849)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279994892218925104)))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 8255365235) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 9298276040562678857908)) (.fork (leaf 69827109511283) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (leaf 136905641238745) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 114852675792889672658419772))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926084087873)) (.fork (leaf 3416479) (leaf 3482023))) (.fork (.fork (leaf 3547567) (leaf 3359007)) (.fork (leaf 3375425) (leaf 3408193))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3375473)) (.fork (leaf 3457393) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 195) (leaf 1138823))))) (.fork (.fork (.fork (leaf 11275395112) (.fork (leaf 12080701492) (leaf 16644104312))) (.fork (.fork (leaf 11275427880) (leaf 12080734260)) (.fork (leaf 12886040640) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 123154966773776) (leaf 92369177608216))) (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 136349643374616) (leaf 92369580261406))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155906297886) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 105564391079976)) (.fork (leaf 13892911144) (leaf 116559507521576)))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 105564659515436) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 105565196386356) (leaf 136351522422836))) (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 139654889193596))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨(m.pinC 0 1 (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464374274,43759341571,39464439812,43759407109,43759800328,362875617185802,362878838411275,433247582588940,433251877556237,340889143185423,367281180872720,499222576205841,376077810765842,57720213523,62015180820,53959954453,62015639574,62013018135,512428528144409,512430675628058,58794086427,63089053724,63089512478,521224621297698,486039175204899,521223545458727,32174977212080062009384,490439906529322,490439904563243,486042931925038,490440978436143,512434432610353,508035312357427,525628572143669,552019000922169,525629646016570,66311589948,67385331773,65774129214,65773604927,65772556352,67385397313,67384741955,60941766726,302267762492004626020765767,274909315633226,556419732115531,547622564827212,547622564302925,547622563254350,556418656276560,538822176313425,538822175264850,547623100190805,560817241296982,560817240772695,560817239724120,543220758712409,279309511921755,556420267085918,560818313597024,552017925607521,552013630640226,36780085354,38390698092,40538181742,402469848453241,411265941475450,411266478346364,402469311058045,411265404080255,411265403555968,33650536567599693697154,472847183614084,481643276636293,481642737668232,508035851194505,516832481087627,2525699939344351588937154498700,110876397709,116243075215,295010370147117758516138131,297423793991242605182685333,28042366043830084112535,229723062631056051436032152,308304126367774272855937178,27747218134252147839132,2535609513438380717716632735901,37783417958417406103711,309522645683378482124132512,301055294375075096216506531,309522645521242297663721641,309522645683343297752043692,111950074036,37634727005355653271733,301050276302176920407773366,284125610047548079492993208,308303240906033340366393530,2535609513438380752900200042685,36749283289814641971396,37192671561568915329224,3763492480381408740881655828681,37192960000856571285708,37488324078818037895377,309522645611314291016175826,301058836456188620449812693,309521760131547963826409686,115170382039,2436528362258832773967503986908,302259497341767518455140573,2416735828444972180940004954334,114097164511,2436488466673677722497690833120,303466651661380148934578402,3763492480676610742045980365027,3763492480381408776077034000615,33650104151658132508906,309522350517430315079471339,110873252076,295005647186089369313841389,2476107384224474260752938897646,28558900526089675536221329599467759,309522350535497500080345332,305895129976429694563029238,2466271563903663596975080739063,32470161148251430588665,3783299521304906568672933286140,85080896283817780883480220993607143677,2436495720228595412469614743806,36601258895891119214850,20284846164662158320711406885867781,2476109802223759500190170059014,166172485690399667443894345174160052489,23909772878986988359946,32321614270791040504076,32026394321216353145102,2466254643221563339705142219023,2515764992124333273787344883986,2515764992124405331381382811923,2515784337298918592861938389268,2377133843235266624495679705365,278084522940468074709782806,2377115705658155273129506902295,2218658173032152630233998299416,170161387127454899856350316260863775002,3763492480381408751883483222300,33945143970446965805341,31583672463447323906334,29517817253581004345631,308303831273912288226480418,308303831273901293110202659,297422908529495076428681509,282920816586794549789331750,282920816586794547641848103,282920816586794543883751720,282920816586794551936815401,282920816586794546031235370,282920816586801150348759339,282920816586794544420622636,2456355958758781259940256551214,2317687329479453326032143388975,30255578934535570723120,34682797512225863110961,25680894517037350785332,24795342688717003559227,295012731618624756815860028,2179001772729533281170834886976,1274163412085754137366683136715713838059844,9813362470711518444406053105688374265420976455,31583672470044662272328,2436545287220307378776486646089,2387020430027524740010880667978,1852175931837223747287237529936,17769470778161000238398614088028498,2079965362136568718453262356819,36306615475246240862549,286549955535124646797250903,37783490024808610926937,37783526057994817868122,19148892559436573398894741836927323,287759176754973586400645468,2218658173031323945910450524510,2228558065830944903022669631840,2337507670653596706381431476578,259945322155253498645156195,15172906370813698856760166757699943,298634195532335740548813161,28042438110221288935787,227305653569584767202824557,290166990302589735440486766,31879811277092125315440,19230042004891512724051655501549937,264782796933714014039347571,1393965405119936693077053500644861850947958,301058541308287839143498105,1782836780018253565551082475901,2535607095439077382511394197886,309521760167550372834742656,3423140386208715138,20528116214689959416857079166800262,2278081712621087464774601806215,2466267943767591037377671598473,32617663014660034662794,35273309543754053521803,1023693656958577940088492220387077054009743,1023693656958577937670197859300049675358608,309522350535433719815770513,37634781048553328578962,369472147034517,170161711735163211439886776132865102232,1663987281658921707677504770458,10304702164991035805212681543061921,2535609513438380717724418380194,93547479525076172403208081895146747496822882963878,297423351269384836153545128,20771713134087214659384079620968876,203121970107112593835692461,37635789863667294769585,36306507388855183970739,1393962083753946968700809828744530660430262,297428369414349415783272888,2436557382677474330519436202425,297423794045288006176936378,2466271568626570575564973412795,2466202654393805274084086124989,1393964742047164214571864809620922657149382,2337458099824475636768634409415,305893063778893483495559625,2228552016921805903403476586955,295005647204103770776637900,284125314881608709078585805,1187040492330027617438443118701383926419918,9813351581010432760213386237824565919777821136,264782501767774641478078930,2525695103493445145635467235795,1355847134777367443422545482879348780569044,2377133843234203761789212299734,2317695794468569520117130727896,36601078573765005840858,36602663981589582615004,2386996253282290156061313077726,308303831273912289031688672,232141061844209301687636449,93181435038906418754085299236491411267267662713340,28272990824623317528704797037341930133588264186727807927939076153654120959]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7837778559349174280774652288486258963384692399469264970258262281439988700593119137502017757177048978771462937965081176803267648211667446055222616073001539177972795175298631151241389328051646778594413845390060238894589039973166288935435527780754806429037560780958015834203228275899736867551288232902188676076941707187190701906369936741484706682766995390986185806524735205709157139028219525385512043721989322577207768129439169594690719390590916372850734340658561830217469202705358783527256649938018210794740422243685897234038780909038855934683964367455594370642631580966261728784644042470150242455648567815324347677111622645821936793179989433388632467606084903731976057408438652628460168044697059062301048486237788488345193716807159641299522663260899057768818977484712120591097846072625732924177614124195389518873069225825111788558637754340055003912517675547431074169657260774887602005918372251191314277582961182927982870406763437019431529560685199724616362408927337991776329857018858345522361715390928033733594975115018883559440492315489997955515030307947795318986607111676993659998003984977369208098169510497218169332281891815095336639814536640117897909464208146052843613832088003336309377002630513028957005272771438478024334941922770480483964116203203724791227599653341612991890099766268515588708102549381463713103733207352917051359235963762389330512237834345423694351816642746391101527454648584525401754529952446574962450684664427349419013343977218763215068227261831067549092072725949873875694296964957815250044432718673428528098307682868615441350524561561156291031543627861335225015035970788246433753746985394720690447430171822084421657637450774838948514631951035636881616286295239194960065334226950387559598239976144351335780100159143012276199107899094513913767334205095121899021103495301860750697589552703874685871871264638457258343389580284970955889238567173076922399553772881994639681106139149535354932175664537034978285687966078423625022932633270486196531297508607371797576624419946980836015743034106996690064522321010631014823599903378061622877215550515009311703496410041094488750827256910036320120650167378353834979189464621139925913697402363020193873299191791040657971970985544765028750945923869035699975856011681679793954031605082552997831786384581757071569203010730792796288568861564697012972995351472112103601317415824317526574102257325921825033895414459980947541032109852565417033157036393728916093810087928155625013229110464637094500853969802166915076069160506419058026751027119247017548966370972039009786490732587614852492620619640349255052987154366852613250019667086805905129391984050690627762119194180839357978841572467901436041677654620965265844461234398797200209511055956688530231660596752593264208488526583737037610033424043745845620112771612456980691367931560311632567008821181593404245149396321458119855700679029101030625623695149203664871804423178269181696065929982269270277844766601529706093225400243180760564061923415583292445245653401042043992649227467396301819414669825484720904252935610481711136017649982741704802964382084378337415130849277288979434333479449264897411441906630311262126250331244088974402135291008221314079145494099902647611454867529034837227106244656308326945229136474204339752570587928318045067432033279042806800012681587562573285535634399613345729346669930737400245885117966914048169691241298810230253692544466004050610774214976077690752269584742451917970217600189257021103012688921002908881858113281008441155888326069006474471669072629849226764874708107375151842725137471190567670879537600977474765397962312708946538875855441194737681428787166025019862882250261019606628584172966606599549898187626473198696420858486654857712214723256851474602782658665985245543513300331602513200729697764560453919911241900558185666863081640829479735277826606026908006293492839292500635029707402126940307619096487187452245847143843537603534973024914278842507223967240802351700502446635122205081041126525387726768380277574176324853115151668600837244221316920548090822324167724385452905258007488994099334404970641987657492611694392418558404974156341182676360635992444661399554)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [290177469963011560450560657,33945143977044304171843,11419370059208856176820748433489953272844522366,170161873895337137517181594064947254218,93547479476040947501061265636365751694163044471755,766340949726834124133494869278358879191082664662930424,51427927407600487373700494815274726169946123121522966709670911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 22692115096751533982954869797656170984836802534092392887524002382892209162010828623253556119257584058632607878144560002182368609289920821861832207845443249660693851050447669891145970423514934816288672046231396620865998443707862580571806412861942899399822582567871424836044047052473073797292247352772643370735704825591315499435483775023697882762920108600662915921985333117501107364018735050690099084735839562012114243673636624973089034700343093595416858961439856453116540002167354729989405538849819425359160959480644158178077475023054204424127690370450828263922322973560891606264656266252487408518267458306370766720010300836159767089720160167180357803859873484820632389583815635101506806523392051903140212257754983755737729467541493234593077064274663645020480099224533026437117231198284711432197571768938694627380339168882537087425344011398732693357338871402144098237287522861750318021025440294414171445479904114974697031351472248803644392542567013997900980442654197060122019208235056198286178003168566857210536854033968372165519039191711781693860704518556696772317765537474175823932905023119046513374760854160690449014548826863989941918788324417758707150029165850138999416891885168965914049172346055757992520005700131619642945842624649654180137703551403196513761200569725695122845074943470007462969961295701127908565868140359781192108734200412677886638370786036322931767085365256436098060338471683964237816417084199940403759979146653273671128122946868071842718507839067883843411166705375971491956386506300200803602673402232653544482334802602626178543278354349097803582331561769592640237525511888668554395081699207350503080448005251317511118731971844567483987753159013735266926569231518733099031394519617453915570762082130946702819655503171800907775597702265177765256404434623542076201609265037657220597985247851971120107331522201201120314287754249887671615753192828710771532012896492511816248189252430930453062304196793078723148490573161126081139013228376141314448333024483020957932534803795357137750114422973611462459749617549771377111855598264861449078887134633281799600505006686360297074551202950824685323054651459999061331653116422077656351162346652580774182574333736828602100533864413915769788425520629270500020357781098535201325815892364870852855181874702706915115908416718978564165789651170080311657383762720178392727046749230745789080596297304893211180677300678502194769208155094036890178154228987270949165093308967385445764610028162119390070434762577351328835357334352784756547429844824742023798732041181604393819254869206810834447380824956301235610247946790367171891096377373289537173657888444746059502828214153988347869980275408448124138844568827952624381040528134978627800342895088803550843844766171318309900267110577980414504608136147623497662875882426188857744470428154390548299896719405748967582815865903608515048027404805673375541497033523818)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [11419370021325858296950645170089516530744431635,37634745028553745962011,170161387157184804202645116086062945311,1393956765868269497014168944010554693129249,1197918894166263069152842245457553657173027,37045548195469024039973,299841940706286436114240577,33059411971728812840011,2387033729982662174168150742093,232139438260495027335861328,1852161422218433069928047449283,253902021745186611139286227,290167877601823504884569379,11419359132290116826919815080170061622288848180,276871759909884336914470204,296214573077765996479419712,10973186357906720902171249620078038520501114181,233954512971094263882655052930997032262,291384329783294536016401738,309521759915375181712627024,299838398426794626219513171,295005647258153567938286935,2466273990020326920764349257051,766317930897634753646581988051972277709392806109517149,3763492480381408787072150279520,227305063381841007807862115,301050276284162521898292613,2337507670653596726175056696749,2436554964677522463775326410158,2337507665930563710560560649648,10526975427363412700744947517036521098002568625,33207976850400554948018,232140323704228159727867315,264782354121709476276442548,17363723554511601278219570327590325,301054999191141112865396150,1257880076069948437562737530295,2387033736919700929538910524856,736403917659438176521336197250978241394789821671806393,20771653702081896955120888212362682,2466261898843615275038140536252,3763488853160777663870545040829,252570520346424086221646654370213008830,155536227815159650639611811560351339967,157532098346906628035911611149226087875,20203617475326897377956381836187079,309522645683363088960820681,169491742517507646206013409467498239441,32026880723170248693202,51428148134855435184834084905148331918812933475825495177434581,163512407106055497607063043837954627031,309522645521136743473452504,19797890041791246993900453969008089,37783526022810445780443,11419359132290116826919814342101920384487265756,37634745028553745438173,11419359132290116826919814342101920384487265758,169491823686778276842565162821280339423,127621141819553426846131104292724282848,11419359132290116826919814342101920384487265761,1388493635803380880063771577897403102270952,160187227716283866765544491098374936048,20689919883639926498508397926946289,218840368746951182229181938,19148456733208446805330909457552883,19148456740462296943034234454676980,19148456740462296942981457896543733,19067346923597937600145199618856438,19148456740462001723018684505789943,218840368747017152926848504,214005108244463998832219641,276868808088453382615078394,291386101679556090804835835,284125167019403718385997308,286540657421341749314590205,291386101247210526577268222,291386101787642481861727743]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1547908897030303444006801248327875073868148361764268721158358691319198786522792480588569348028672589729619370789115514598460408652647770597747874602177728879420673929214517068041439428502426121954087811630247211726371739437837750140398324243326961040092493101026997322688532562006166063169680661756518855392733042121298073422465443700645043614696802517056053244795041785151883906451467164590626500580780290828143032880776700852757931772020227837577331757990167246274760985254146573240686093044150282265796911655723080958529876659445010591400534089771143960133526662353789223980250594137366326969272656766081933740373725371914541907025241339046126714220400409422555542855120802768358009414891452011841578554228384842613031896485117098304428419720232855248785541955960764908112087855743549459751570108170797316944126766326024825628105055944696392858156693678000420170120035012598267194169305412081263980501772187329536158519965650223722363736991192048477739477822562745890858383128888627357428138206164638321762938610015722603181362317957461571890936130680616228601704518580766331729951146720333796805230307954811913439070460783634107337507636720619046047221570373305433769613015996013388721666789255329998926368015684074210301017139835986255412080577417254776083475988215186538423008901261159349589053672869837554013308825159531384356238339210265413641495412465854514632373645740554217190008102729936981768041821038545890741344796111671422747651527169986213264547735844317295914366861049595286214891840270299036245397978064043785349340162546656180240030111141735401342398590325973461370928909676188952701546211290997287472867531943067582628092704341323175457053362778437667685040172461296167958153671116699878941112059753865055675573175559327922234154205597951603776423710982185345276710059254341640587808143387647294581823296993544221155961979863570476759399648408978413124195621735451701308185708997778596620360624534992693491379132329697099821792924951592733439670114263569507579116357170773482341349039411708556993132865250338318664321082095544692378175893763588598941009144688659027689331056758657798307668046368658251563481805746473941849726077626282439439605787107678068703987656993777372074122908878471586575113128288012750021258547040612001218292070506213889329824969526460443073489158480945916887978163705288457297707604494888282785818120131869114018775077430816609392594754564860429230779078832301024823907783146679737545827812938413517885973852310792307680174510637997827303677563141342455432223151670914493356524330883059556886588523036186819848487090313095360227379903094421847933270898359915515629819853626834118740190163851656921133680546687059172527057715221521455554264108529551624703877909944377828488185901250247975168023601041467120224871067973221390582884986228873813653865686954757582982347480476211689527525189819863916645353881140272523732231005071161425999358417933726443496239854291575620603704124316052456728826596318771990540844459814151111688578930861095911964324438630870856870515080832399134769156424856414495739769325899026009141292970212579935697374469891291379959685279938613371237391827855182329365860195878848192609137107917844111077107234989100996990861124028125884706974097196199339448352688689836086015558843604899118610233920015850684184972019059603212000031272639336346384745926630901383187559447650254908)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [226094366440605892532770306,11419359132290116826919814342101920384487265795,203122709418212138513864196,156864157726819159379129613761004180998,19311191457601483733341884688635400,1023693656958528416440668339552639905961481,19067327115347054868698093550048779,18580549281233080221712012444702220,19878623499493859681550507875505677,155536227815159649901651963394949125652,3763488853161065929439658776125,2317687324166160469476964046399,170161792696418813031591399460154119746,33945864616756353701447,34536232493505190303306,218840368746979769531504205,203123447504174285474502248,162181069709961241460253812218624480875,170161386592614026819816382189815469678,170161387176932604660361314880172856968,124962280120352264670501140842629305999,281713662087026933195380372,286545674935613250080085655,286550102154190940372473496,301056917976691580769408667,766338758946249089618397888319787614968387144909067934,210377887072750523273975458,286547593396996915873453735,301056917670446806108214953,281713514260802380607264427,20203142048316287855844989022246575,1355841817297387687451154293408890480760505,1393966071680768576272063909649393411954372,11419370021325858296950645170089358201070032756,51426725805370768604174649126472330534439281689502557859485558,11419027014041464830139010967697443994520000375,766317930897634753646581988051972572857278193179006840,139589106786703696847567753974635011723571139417977,299838396859524362634794874,11107018028423253301727881230134476246252525451,1274141479417987313995967982243080301713296,28272977338064149050007703317062133044600497466382003326129087059605067716,47410312535820854820718672175355568346440825633564964880127950,86238855969008253219250352751473478717586061662163,116928695420086246938546573974037394115703254292438,212794558696989165735155671,3451291181574379288958487089835862725220247390801070897113515693447138,15543233653049982901230834588507242961202792432550883230571862884684943234095903938552,213516403248278954053107676139418363874013836321152331039110865485047753086975]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 15274923221684641391181303707054076977656591020761769565090238203529318748053811370208007692369087595273112381064812285133435996470863641890196617268577346460499081275102650807870787722585550791111637059478405132088479513052955620761492677774504385104512521082579910677358963693201547268505336106149469725146837329765413996717927788833910858560201896745524657929057811216279556278089093631429543051088083082107836975974286801496204038937494125072488884114400205103153345075173472681934296479620902511336699112709031284935910391388656523441772596580591554566258827914872118376519899750445435002503373714769742303687721530355817515304921086203608652965524817027753039605622140387943026450067313541968885511265180131101578763603146352199113236687812723334424354171860246001775555048421025250893136189512159089896841848539454699045198598172949965895923670769860982554125512954072623680444972551829690144492031963015143809904529304086428778989520267494736649762239063011933324899495371945413233675187800930063258725639568728240187847525510219730921474239037550238074613328719754024444958760573385711560797539899300590984947382151947963235051466972921535269357842021626607947376733294598243011248902638850979463801248095058692110480487365819569113674073192801260275807982702547636850923436891284231661213761325831918944875923866217941889606390202662265899336923792108984905163586215907438015673005422250701952773679757583132434216682597265585705307515662569334230276715916162843543423137483493388471309676709193312030947969068283903410805104773209351510952024142605633971325493111924121046492014137248362079821824180212917457678582943200545512711154619924349136953688702255299387820850780365014598059578932047919071546662971474352043058470961507175073589839448656078721243602884091865870855362981398778826464042738426206823954363606127671673613509089443651431485335614702009495595699675027667108204530673121322950744293041991414575319855455462338502316970966097854267190677519966481409579276063155196142496417242015539624208106537962676833325771513216835470980372342431006422184479496668001059786758959737822208347739278557359180312078027972167015036513965427358919826858331492552639358036391076290338882475384732760206591581266021713417123726819077206855931222409012184766651979679944766792546319867219656625615938703082415431545010385097873283461137781390098949696597706923516974918096652805426124503444173540023968171364429835946139420262726421351487727475511911418893555635335116794898385468744063034352518105282990209797424559624191709963563347244485578820096173958699461767380553589717625906843081421011895399227297649426241947099668670019901041336745899078125610080027245301859441023419879920298097488881045380265066970086867744792573917676773042574239575014135969517736837156801404355086692587932639293802627207859387021880470544087264403881392112950577915739197311026036907690209672869913161747466451688872346479106065805226036361786192951973369279207332535126686020256284000280266258039943875409917127392205948420418062820654688051670108640199834221388431742542943096285791969067932995334055813654367855275238446965700661417567523199188291157349962902314788208324546742193240279348953412001068485612543521442606629239516762248196831593760933301464662015030732263225428782395425342)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1393924196049983499772828487116018299443532]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 333 s4 6144 (Replay.Compact.unpack 333 6144 1518921250779384522446392220267695168606168166592851983760781997954734760492304038370130050493856905828355628924039914961160956437558480094607297962988455524347295272178951140511706210912869350937991401996930695975439886546423429568238006758026857770000208378257702763404043034874114218921038268407352168052843681695281439273120548463297035432962835808753130066395962352710251256348811486150976517070663074598851189280802958702580848031397745672768535533412881130162830753186378408134664672858683673549516896700875581122726156134961270927908933637360547632599138783036126277181607543160891019110890442010907365982279458698658191110009316231107158008977753349791322542806133781452951120265843488827117133417095744617529961544642844244899705210523772864385233644245989512331376936428846791796639488292549690582468455848945032103091895754890118588161822199747126924150536885288642527967913050294899643207460856480384136051232333976110276648246432146837229262420931274286116227111487830300736277308244225644320192732824352506248934952629537132772932193940458137530978790038684647078924244726881282267838283630265945777099748715471808790754989453645971969736258324024349451859121975676995001094092324989553539659551565483799747367665932911982918953336121636465562693827958646420924214567960415073517281725704191728146526032963131192441375775455493369614483310737081950950146248349580982323829812403623130083991901102012241845674075152225861151434863555131809364951200527783811530635550650819403711361310240803128743383073841308370620714585279965374472487139288750357956667696685251751207221844641314098313563265411573512446344800989271111454720193436405568676262574996981746077478371078081698253243614641403856361286463989261504478097459843769307607824808661122572329364410186948782225603150768782951052473841105512358491810694711825221594085315646249589789539063816)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448825370421123910959756048409929434996617731528632303616 := by
  have h := step4 (step3 (step2 (step1 (step0 (start c))))) 6476
  rw [show get s5 6476 = 115792089237316195430448825370421123910959756048409929434996617731528632303616 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have bit9 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430448825370421123910959756048409929434996617731528632303616 : Nat).testBit i → i=40 ∨ i=44 ∨ i=57 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448825370421123910959756048409929434996617731528632303616 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448825370421123910959756048409929434996617731528632303616 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448825370421123910959756048409929434996617731528632303616 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=57 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
