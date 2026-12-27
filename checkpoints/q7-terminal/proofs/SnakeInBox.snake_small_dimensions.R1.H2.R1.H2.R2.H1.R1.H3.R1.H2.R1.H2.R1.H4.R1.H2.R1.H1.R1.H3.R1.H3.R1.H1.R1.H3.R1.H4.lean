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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 2348965891)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 20341837570051)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 7231862348606289805445))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 40133852274697)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 41232558546947))))) (.fork (.fork (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (leaf 95118293082253))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112711552835717) (leaf 112711552966797))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842271574514024582) (leaf 44532435656719)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114909770817673) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 98416291111043) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 46732801155093)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 1237015)) (.fork (leaf 17044108140563) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171)))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 84122774184073))) (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 101715631349911) (leaf 119307280507017))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (.fork (leaf 85232590957988797898440714) (leaf 102815008792731)) (.fork (leaf 102814874558611) (leaf 120409073885339))) (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 1286173))))) (.fork (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230797) (leaf 121506572181645))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))) (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 52229017165839)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076311) (leaf 122608365592727))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (.fork (leaf 35736342749213) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357631641)) (.fork (leaf 123705863954589) (leaf 88521223381137))))) (.fork (.fork (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 8265006124671624741008))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019452690563) (leaf 98417767637123)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 95119098552483))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 99517413531813))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 1368103)))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875298467))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 101716705222821))) (.fork (.fork (leaf 128104984289445) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 58827026554915) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (leaf 96218878664867)))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 129205167055019))) (.fork (.fork (leaf 8633859947400709554314) (leaf 97318390292621)) (.fork (leaf 130304007577771) (leaf 95119232770189))))) (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 97318390243469) (leaf 130304007577765))) (.fork (.fork (leaf 130304007577741) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 61026184060943)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458762415))) (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 132503030849705) (leaf 97318390276241))))) (.fork (.fork (.fork (leaf 132503030833321) (.fork (leaf 132503030800529) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 33538930286629)) (.fork (leaf 93091568025196665124454420) (leaf 6936804533563976614036))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 7010591510958326464662)))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993)))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 1531963) (leaf 94905178124558541550665770))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911211163) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 1564735) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216607263) (leaf 105015911309487))))) (.fork (.fork (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 35737953509409)) (.fork (leaf 96718788228421268288176160) (leaf 55531042054213))) (.fork (.fork (leaf 55531042021381) (leaf 117111747322053)) (.fork (leaf 117111478853765) (leaf 125907571875973))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (.fork (leaf 5302198343) (leaf 4899528711)) (.fork (leaf 5839118407) (leaf 6912860231))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))))) (.fork (.fork (.fork (.fork (leaf 14430052551) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 48933166964745) (leaf 114912455614661))) (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 6107553867))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921869))))) (.fork (.fork (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 130305886871749)))) (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62127843418129) (leaf 53331750363153)))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132506252353737) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 63227757764691)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9003002018649834291348) (leaf 103367511432038939215151126))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610110881991) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 48934106603545) (leaf 53332287348761))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))))) (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 121510330736797))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 140202833862875)))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)) (.fork (leaf 1843297) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005126304) (leaf 9445746396616225063072)))) (.fork (.fork (.fork (leaf 63229100073059) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074085041038983332)) (.fork (leaf 131407277777095) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 108807751456828358694338600)) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1925227) (leaf 61030211084363))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 110016382146554406048989228) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 1957999))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 140203907735787)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735727)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856716849) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))) (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 8255365235) (leaf 7986896995))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576213))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 69826975260775)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))) (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 9445854497302812360920))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))) (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 68726792364093)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))))) (.fork (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3416479)) (.fork (leaf 3482023) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3178761) (leaf 3178765)) (.fork (leaf 3326221) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3522833)) (.fork (leaf 3473683) (leaf 3227925))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211543) (.fork (leaf 3326231) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3473695)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3211559) (leaf 3326247))) (.fork (.fork (leaf 3326251) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3506479) (.fork (leaf 3522863) (leaf 3391797))) (.fork (.fork (leaf 3359035) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3211591) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3473749) (leaf 3539287)))) (.fork (.fork (.fork (leaf 3227993) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))))) (.fork (.fork (.fork (.fork (leaf 3211625) (leaf 3391851)) (.fork (leaf 3539307) (leaf 3309933))) (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3252619) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3473791)))) (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 10200743943))))) (.fork (.fork (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12885426183) (leaf 12886007872))) (.fork (.fork (leaf 647175) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392)))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 10200743947))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 105563719991326) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 105564659515436) (leaf 11543371820)))) (.fork (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046)))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 105565196386356) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 12885549120)))) (.fork (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (leaf 125357211287616))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14227767375) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (leaf 16107823216)))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 136353669906516))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)),⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [27, 29, 17] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [38, 42] (by decide)),(m.upC 34 0 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩,⟨(m.bitC 8 3 (by decide)),(m.bitC 9 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 4 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 3 (by decide)),(m.bitC 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 51 1 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,9395867652,36243148805,37316890630,39464374279,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81367350284303,327691245096976,362875617185809,433244361363474,362878838411283,433247582588948,50583172648983,59379265671192,59379802542105,332092513292314,340888606314523,340889143185437,464034445496350,94568470122527,367281180872736,376077810765857,393671070552098,499224186818595,21208797220,19596021797,23356477478,27651444775,23354118184,27649085481,55572729899,57720213548,57720410157,62015377454,62015639599,57718050864,62013018161,230919187501107,178140479787060,195732665831477,459649822396470,512430675628088,477242006474809,512426378563642,24430219323,398961164933269543421546557,55572860990,58794086463,63089053760,55033827393,63089119298,63089512515,63086891076,34536232497912903700550,178141553659975,239714206650440,239718501879881,459650896138314,486040249208907,521224621297740,459650894303309,521223547293774,450852653797455,521227842523216,486039173369937,521223545458770,21745864788,25503961174,29798928472,21206896730,56109797468,59867893854,64162861152,55570829410,32174977212080062009443,490440443531364,477245765029989,490439906529382,472846644777063,490439904563304,543216462696553,208932176760938,204533591281771,490441517404268,486042933760109,486042931925102,490440978436207,481642737930352,34536448719079703908465,525629111111794,512434432610419,525628572143732,244120844341365,244120305373302,525630184984695,521231601340536,552018464051321,521231599505530,525629646016635,516831405510780,552017925083261,33021399167,31947067521,31946543234,31945494659,33020285060,33019236485,66311590022,67385331847,65774129288,65773605001,65772556426,67385397387,66311000204,66310475917,66309427342,67384742031,67384217744,67383169169,60941766802,60940718227,302267762492004626020765844,274909317206165,274909316681878,274909315633303,257312834621592,257308539654297,556419732115610,547622564827291,547622564303004,547622563254429,556418657325214,556418656276639,538822175264928,538817880297633,279308438048930,279307900653731,279307900129444,560817778692261,547623101763750,547623101239463,547623100190888,560817241297065,560817240772778,560817239724203,543220758712492,543216463745197,279309511921838,274910928015535,274910927491248,560818852565169,556420268658866,556420268134579,556420267086004,560818315169973,560818313597110,552017925607607,552013630640312,218839483159155665702949051,2317670402008590994683928187070,35421892403824187412673,2416686261896018120986900336834,2525699939344351588941450088650,2476109802223759511185823535309,309522645737434884140306638,295005647204103767823323345,311907879299243541086212312,23909610725211147210969,2416152795,4026765533,6174249182,10469216479,36780085473,38390698211,40538181861,44833149159,3490025705,4026896619,7248122093,11543089391,37853958385,38390829299,41612054773,45907022071,402469848453368,411265941475577,398071264547066,398071264022779,411266478346492,402469311058173,402469310533886,411265404080383,411265403556096,31289353326164871090433,33650536567599693697282,394124871286943072905269507,33945864629959086248196,191337842970885,472847183614214,481643276636423,468448598135048,472846644646153,481642737668362,235322603573515,508035851194636,516831944216845,503637265715470,516831405248783,2525699939344351588937154498832,2525699939344351588937154597137,110874169618,37635807919851809476886,2079965361398734984301899256088,116241502489,111947714842,110876397852,461828554846805744978694430,461828554846755158853521696,473913975381508598435877153,2297839181240535331792960917794,295012731600610359648588068,2139382855178826834701491671333,2416724952245188803111183749415,116243075368,301056917940763964056211754,291385511383846930658562349,36750364204313750999343,20771653705709708026163038458679600,461828554846805749273661746,295010370147117758516138292,19797493857452180284986300823703865,2436495720376259463441191375162,297423793991242605182685499,28042366043830084112701,229723062631056051436032318,2535602258997767020459779199298,30551231273664879989062,2466273990020326973536880857416,110337495369,1862087914042038434918423728459,478750269027835068952154444,102285480270,696981374102783342633197795423551758405968,3819501137640591698,267200943162201960253231444,301050571450086497807700309,308304126367774272855937366,27747218134252147839320,2535609513438380717716632736089,37783417958417406103899,255110504842989654262878556,8600633083084024076584563507335525,2060141394480546736185683612008,470287788290532664729211242,105505984875,20771653705709708188292620749050222,67797605706495997883648211980384342386,309522645683378482124132723,301055294375075096216506742,309522645683402684265075066,1121696972879479797573877312588531775771007,27009186215327559356800,309521760077484981921517954,170161387157184808187556202357419348360,70456386216624327301416111297609929097,461828407236833154376339850,309522645521242297663721871,111948763536,94768894353,301056475002715806500065683,309522645683343297752043924,309522645665370692764242327,20771653702081897369456455469699486,102286004642,3773395998924588214412358717859,106577957284,111950074277,2535602259293131203978389131688,37634727005355653271977,301050276302176920407773610,114095002027,2228539926482603772240298643884,284125610047548079492993454,308303240906033340366393776,309522645665377284733538738,2466266734841771506305476989366,165507466301828424719526007485348647351,2535609513438380752900200042937,24502408684908899884795727566016956,2436495720376259463441191571901,36749283289814641971649,308303240906033336071000514,309521760131528172617109956,37192671561568915329478,3763492480381408740881655828935,37192960000856571285962,37487819638276377055692,307100217846256132972483022,309522645611314291016176079,37193104116044647141844,195869154644657168963539414,29856974740725743986936144111047128,244588337076039802588686110225809773017,3793203039553154298817187156442,37783526084399740719580,16877015031739133515244394089550301,308312391481982579375968734,309521759915355386745229791,301058836456195225305223648,301058836456188620449812961,4594126867935236581,3773395991840173693417729036774,30551177281039104840168,309521760131547963826409961,2535602259293131199580342620650,115170382318,37783526090996810486255,297423351269384840449135090,461828554846790351815905780,30992789678531565930422283925426677,30992789678531565876414272769593846,30992789678531565930457468298039799,301058541254246842370396666,309515561052550556100366846,1208820557817180997456623855698745792336383]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 112052173024533904345846503508390780154801642269990825413173353370543763708448213780034212032657692166805693211914510920708243511326951669484035132062183444328012774448423063412532715448070825842976062291345849517730224469791113524083309879743595221210246788662646345378937904655109045301938429306663176773005358739617692022350474079086011478311745004309714110655372202323611142668568693444136928647135046273378166663804165417943771725759026526591949020254701933890462797980445324797578192691654225986124391795831310782629881205318387134906202559070535950614024903730475007354933232593278270798563428545122886171957387384618630294169210171527698031778750660808079919276902822080443955045777407627078519798455586954897860076441931988060352145114019111898106674772125786886196100012929608003926286231730670601895061482145941497003286576995204515333551658931460822284073711137264831340865267804115664800608205352999403839234215912184631441595402283207871421919879718579596002515693630419469257172263070776186885281161584292068312012687647496167852042435559538288139674549728140855986593268531298213150243093961648327027292812494449657322231020372346934243836901288446957109655449276184809631674951854127949639787338687583413558682875140062403132935477455861847635824299236906618777822341364139342570559735658410773254898906615284792960507222545379095564238028869803341294726886188392068309064028574109032593108997927100030734605968209150835983527960513723075773298749112424663165761189676266366414381936250776904238411447931591344717582299006163192055528927484230761878451998645874496395290593222673435206912874780229259427505556425553296963495673100415217409473872938436194961763246547097469194207027680966518380277321124027863393086249583181724940813485480983145697721109713698240481983662185238107243017600433043152504156917029601982969918664369460074307221515905269568851182640915393746468718253321824404628068372672731335435124828082788629691849216392116730141835550311003044275428856740389627810735595219005581319603898224420064489717593647734908673580606296019383710031909095438936504018514155930202648675542193133721811699992064932122186431624039873362283222715555256959840149040322326400020388474726385766737468508175186362818366377660930256422976658763471980349810203492187942428614830942214669421391390300198052178958407193355952817933726674545290681055651171775101339437349872520848133984685190012338497600756218279651698003972979402767486469273580136471293915695695572540355018623231605771813213215179751884895009768172961902838868920387849452241061600745721919517627798680220764391448588178825584168131604487532768044238895344870263224116559611632941048562132705699877135310312401723656885862445663532076587184125184338742058237178029681264553648006337995352893026551590281942181890757236910889196400490288439025140015576992965920876509532777986879643314679877415952669479448347591111800296112614475063969094278461681091738829416973641032313388182032538510024710557560873436865215653711532543674349602345918944985222252278933979156429915913037806877898374101155332814253973227729684093861713071013072365144959094024241696926586533759930686628506228355234146441040550270239737849437787471044835571916352509805091543400066146062765885727547900961411933236507279929593626615038418959247333197868230108574200000711025113789942536843839106308901172893228959921262648309179506311255264605195829982015069914015826928937982388887863350054709563824806728627039798696113095245907838632352001962908845592598487645612552754812845563594836129902161493581199245707310121333211965789091472367574710107295496165286348202529463999934723388907119951080215310183853562602048704493556121106034432955400476392469451685399929715776566547408414936666474043101683224574539734645730595653371774760145523882379609008454564204544379650020741415493301139019936911649550194281710293015217007230656975871886800699667111106951354839223837110724364080303058519562982737224401334464564291163320523637084873884410517408084424231922103970621313949638481278823661456860098658161150457903866745924951439328657473853652750427424368731649265702506303645335899909483119681474708699077770569837600583912745736265932458065931143383641713457351360514)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297423793991242607867564548,70457359891139638563532955323616924172,110873776653,23204007592447390939370031166296593,2832560357779561272978568679956,302259497341767518455140888,24502240263406274219370601326875161,4248764971648702732978275488282,3783299521304960605267365433884,114097164830,195868859424670205243167266,276870283918123871910335013,309522350535497500080345639,309522055369566930322854440,3763492480676610742045980365353,13470989573612521290281505942024016437256327724,22068380834827200363113491885986349,28558900509164714133691705498047023,2436495720376259463445486866992,1203382022932770409148087100949122848657979,301050571432061101766021720,2436488466673677724694029636299,102821303087,301050276356220114594730808,3783299521305122770042350048057,3763492480381408725488492254010,2466271570988042082564615312187,11419353697741780588753284633000719833286185812,3763492480381408776077034001237,250275982228220416477336410,36749337333016075899741,2079965361398698948907810526046,114094019513,309522350517430315079472058,110873252812,6277847106710915174164852369258558867857873101233780560891,295005647186089369313842172,20527848774905610296506639252591615]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 155059793786000859054129362023262289530731739384900867146065404411795376889152189121526756993424061856398480612626655602607928441380422150019806925072289358602881415326179568079944370525462119425708795482900348911223648869174877349297413050807037792786335816464891161731643817634570614837040635319620368957772801906598536782241863606996998612722738210466470608548574192861631014242392684618257236355340892592507580247006053868711212308790684154085202248900672672847185903734722950554343214545672187310936258187906338759193338081149439061410371196781959196620974878823992602533872399058181833301712748863264519756223547640347585184163159741735368619374456336022948016688553237031210730516459586169738364120916510041482315131150126517517835856953803109965695866004594310425174987502979043878448467418207290756649808555589680356514981362025300438224783229456353166793370779373303560386194725077272041928198193495360403224597480439129571132059883212178028432498231012770714287606365528036121466050689741870369438839485549408307959223307149647815745595174770054624077900724197827930570063230054693194480886244210267867232296901383116150342907420245410775109207763206854258934343229886900751761176858198779101915793387665710406045062502497056973650641867151219417501045547371306890687170011506835852995999670931935726652970004525469368538713432364711809916985363522035933949637345226691106945382744736934582322138497021071794955609031131093989608289000520425871624735888082098796714222161735470420473632150509465610191523009853164334249287543294453029931311999989009972051612929625735625425795623592682840751738075929544197196901581165180632806560020377238822793396275289614722085074898612634379175698715886544521982775215985975840032793796335090345315299567543778827224031185532690431403076597271259969594310501774973786394375781485546469443796497653437834725815455057628553529343185065370383012781374942266239751161860634227176412299497248270593602587327160458333145823067511312081950275523679215254259832679848940651340255140678319562400408818015195869772220605473279296027799118581679648409843547391496604570660202020902571614510750561558385533974871814534028436679905313303455217517923409321289230627625352421141257960181897998329017314405174577139035267073017017331789214375919224837858433022712625936367853311051224474832765683585031033089095975077047089219078531188408193914269060433077814523986895478932168068117960611424712127025909557411826011396755443644123940277131840493085629664648416477236396753573449717183947841766645207160581263967097180015855082920346602093626450212891192921741525714324293005324772065303723798222653400782195962873571166457509345157832818501078839470035431506447803547289152134237479100320170531624398045786659548664966635028300954868154140501436963778444624102347277459240236726732573493598203948701673656390148407938129138946065465669283653963062876844584189209208339879173066438597513904038403891537552804525833360144992280840090355188717719313361445073709548929634053171749498928499024)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2476107384224474260752938898437,305885979634683029876970503,302259202175810550217937929,109799773196,2268127411667032521142139196430,461828554846790343225611279,1822468994867658184605565195280,36749283289818937463903,2535607095586795566837647447136,67797605706496000835523644320311874661,309522350535497500080346214,34831632655246777521256,3773395996563080669823899800681,111949288554,2466271563903663596975080739947,297428516934256594264888429,285340734711801393967174767,301057360662648111433389168,23204334447303388507430738125689970,32470161148251430589556,696973397761173752458366480077895551161465,304682956502802060767794301,3783299521304906568672933287038,26043881735241000870702729293337733,85080896283817780883480220993607144582,696981374102783361978372380764608531010696,116241962121,2436495720376259463439580763274,2436495720228595412469614744715,23909826915584906826893,28337117550869238256783,33649779844097590301841,35420667275173707650195,36601258895891119215765,23909718829193849738391,2476109802223759500190170059928,166172485690399667443894345174160053403,421300192842632280947826106164813034839103860195996533690390156448,33059484033738884519074,23909772878986988360867,32321614270791040504997,25962752021863695313034906650055846,297431911243254763545629863,2436488466673677744489534002344,37191554706249824998570,34240472037204135482540,102822352046,3793203037191682791817545258159,3773395996563116707419159270576,32026394321216353146034,37486702611429177889972,459410703171527897864082614,6277847115115664647856207101632458065115805701306576147639,6277862078700446210808240673808556314504684557686548075705,6277862084181568032527708739601673208698736693580909647034,6277820180006622480879238003550149567431997118683037439163,766338759927525437155248347511145799528612798785787068,766340952179981433509625653038394873953142282684601533,766331816322898932263365752666832991189477573711500478,6277772283674250161570163720690035999058184783028899157183,6277823170969500184007788869399497716760484872093233976512,6277847116212326213521200718571796940341478914892018095297,51428123608937181442430795000646958739054883788228799726228674,6277772278558369933823194459238960268643629952409076634819,421287737846640188330363517109968310834349652053395613854133589188,51428123596964925315578831424826389981930744527380311344288965,421299188236566561313382618516376772726332798625555751846773396678,51428123608937181843800649772695144244567205407711533357995207,6277847119135150962439366616662870435458741243364737684680,766335836299906133040744782394296051240484080832615627,6277847115115664762193740924228621043151729370565633774797,3763492480381408751883483223247,20203716526246517828588604154877136,34535439789602838222033,31583672463447323907282,29517529023204852634835,309522645737445879256585428,36750039967126250624213,36750112020318482076886,308303831273912288226481369,302259202175839138057458906,360275538129065881879254235,360275537912893099765470428,340930363831955191593768157,336094070185619924984599774,319167042423477278177629407,324003336069812544786797792,355439244482730615270085857,308303831273901293110203618,308303831273901288814712035,253902021312832249476519140,295005647186089374683272421,253902021276796855387788518,279289906697023172663088359,8600633083084024328786146398639336,4199191752552384344279103411433,493257378863210619048629483,4278463442890525758129441543404,4278468280955347790035913348333,115168220398,4129915476241102157048018441456,116242486513,475112864947218479671547123,475123491568991181428036853,106580186358,489630601404366731524510968,109799249145,109798921466,109798987003,109799904508,766333278002964002826011881545613109628605934345786621,766333278002964002826011881545613109628588342159742206,766333278002964002826011881545613109628557555834164479,766333278002964002826011881545613109736696723449189632,766333278002964002826011881545613109628575148020208897,766333278002964002826011881545613404992688293858907394,766333278002964002826011881545613109628390426575869187,766333278002964002826011881545613109628438808578364676,6277802213400281111150689333621675894032479034956846601479,6277844123421857698325203585916912805630989930633782236424,766333278002964002826011881545613109628405823229531401,766333278002964002826011881545613552566640883535320330,30255578934535570724107,34682797512225863111948,4863953572553266447,93544669299027679888558213481097162972281508861202,93544669299027679888508682581193923860594322445589,37783417951811477476631,2416677798529620899475105158425,6277676489913423901876788304625530162393880682572878845213,6277736354482035236265670915927339908583236172729791419682,3819512132756706596,766333277378477800394168452558373983234215501133911333,2347406355559875410397355840807,302267467019816075650635049,2476164203885642158507327034669,162184639830051325739460439622682809649,766317930897634753646906625565154449038205184999036210,2337458099824385558176601314612,264782796933714012697236790,388084079814264776556418359,2179001772729533281170834887992,6277847115116021595894988897138947276300066619982894994746,160190797717480926928280161294508758334,6277802214130496690152639636212565172477911865681862071618,51427412375346794284704189237593735151018097586809695800530245,31583672470044662273350,2387020430027524740010880537927,2436545287220307378776486647113,6277772283674383966041354904428885213367820673197935039818,28337567983399742739788,766317930897634753647555761716136925807129385973978450,17769470778161000238398614088029524,2079965362136568718453262357845,36306615475246240863575,37783490024808610927963,309522350535433726526887260,2337458098201018016701543388509,304674690433802034132424030,37783526057994817869151,2535591377779136125314677609824,2832520458062155433599218324834,4040787420632753455921579234660,287759176754973586400646502,287759176754980183470413159,1822468997229237788991648175465,295011108088942715088803178,2297837972314715717163786212715,2228552016921805903403476981101,6277772283674250041788112027358857605755895377452615472494,2238416850724183394544560215408,28337495925805704811890,2297896001934901052658784933235,6277811195058816379225359963639179986831533079281907668340,2228558065830944903022669632889,19554580316017968512786488715548027,259945322155253498645157248,6277676489913423901873464666698888410850201934835366630788,3451261559077653250955205762783130269328286087055320226250762210383238,93547122446337056181690384448461214527635575936392,2436495720228595419067758450057,309522645611320887280113034,766334374619884618621064533638839244750999234389874059,14280529874316782128285604215362957,28042438110221288936847,51427755753132670966462262142339989179215632227690981348480402,290167877673881098922628500,421299389398124103295775114488482404726692993924948544269084661144,168822178809387606603971444087015478682,31879811277092125316508,2476152119645536931389383808413,209169109619915558012523934,6277772278558191511528052602048781736655467608792154641823,2357323175976059072650696005027,264782796933714014039348645,227301668748550692085339558,3451251684643306654974254905150538658247640674337215420928691967235497,285340734711810198651147690,259947093583189105867265452,2297859734160186512993977931181,30992789678531565876414268742538670,304684728399169195787818416,421295773125351743961209422145838690064425461884347407659011806643,301058541308287839143499189,227305653569584767202923962,6277676489913423901880775988612884910012592103755330491835,2436487257009826217531498337725,2228556853214911784722152953278,51428123608940468750613682464899638404272951860711691696608705,102820189634,3793161928547610526922280998339,4143813095423579588,461828407020607583086941637,6277847120231277190437543805325539998161875779564229498314,309521760167550372834743756,3423140386208716238,309521759915285021760067024,766340220849457727771655784839773534590718198054000082,6277859089198936269760669222868843382462821382739757241812,6277790243337075781098225312093641368215591075089548187093,6277847119135507894144594799964298891520226141095931024855,94767125976,261155133526676654541411802,6277847116211790875854384290285221689653017966048525555163,23204334450932379557535878146889181,493260478438632557954405855,696982703330798934589699265315005591983584,3763492480381408725489834431969,93547300874076715909615578395863370605553952101859,6277676489913423901879447085204987967796663272251764119014,309522350535433719815771623,6277847116211790990191918112881384667688941635307583182312,421299188653489170664711328300971509497490484708143608914091841001,6277847121327403418435720993978303622699088044306178905580,301058836456188616423282157,37634781048553328580078,226096137382062596420310512,2466267935355065087440246281714,309522350535497504375313907,6277859095045790089508148270886677188897039596614946526710,4080405121582948001592711845367,51428098933348371407470797862486340926045005194563080087279097,6277676489913423901873464666679078951041831047871543514619,5709682307679990413227103623625420495244989951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1065548980987204460315505515088068488765909937901600023529137557423251230436472858657721592877467198921130425230523233344228723453295493745123193496207330696702883075012194981537423208755354108567104237533205476157056821043384872220331195954084501088861349954513596322833326774152835832922168049897538350808023115454313653491730705379029409372901978670125816335969883737498910177184593941329293883394382649523135754022019350030220890750168056338783510816726431794658385805734230983319892064987544106451961125342221320394042966999504056120560404237853483784251198855369083773841160225572388791914329423280274205036515833344467206545485382764666696674989620000351380508927908068735547095571163637405457812046047238378806545647447590222472230474625414742457154593635960959400905138641770165397408748187130332457853090214480117427084389711479676666248352388360468130523039874091742973016515029757436332141468365370659004675883954809639031917385617098874052245278869454628656345382926155423574328441203247551175259371654130087278866445922872139994671326198393733742791297825874605527639810415685557729143907339667271495502577926896676750633672021018641877406191687541111823608508876252823954255578370953059972528046204062774351210619926520085637158287207802915825481924786428731780516005183024186995775491197291703363945808477511110440605521957425830445734972553066960335802602519539155664151538424195737108153735954910599660285802858516182119780225798451111821250513336831560057283000176163022275797467894108433092586911121549198518541898045216412535457062397911401623392304093044876249861391959515743469934031344384945872923399538929072950971141827590936384987035685792456004145403712796903009951969005752891456225543391858411912453857044245794545280510300218763931468749292161649622647613023046673007390497056070261672094415057191659589831649313025118343319321234791794197018652693776136504082160463941963442456000732843649577692762275435599220184301248020907792949680981342398127748149342785337577576367484519722853366018468748654142583738299549498556874350766409861886462227763714755801942947732114304796957062171187097367233054374312552980145826128006931908142354167566753512076249882127729427570823500956735458922123190263625872902024008291257591655987399721048829976276755839705455115110277442409019297479653777374903713464436601058815546421657067029895549479997265826963799535769438141319961835368567179024157595769890176716281132240377081536393580662488976114347710841422129509959531815503364825155281098290413720633421354779307887995052037736599025833670408068312736949536165614287669891786611819720689634927381947318907890388953922680028483671443760288733244581835038554469900357429123534312624636718166415354143709678343267182852788505929938834588215128339841933782877549768493514432761171903203822131409321774789800782775471627963156263315825695079689620986890656627684625664483804840137948942252866784138498806369091239246332147111597012305691605289918600431476335879732844309157332013458428198662337401064583149110124640788500908928359712286851652991598293398202761963020147147446402354919875971158778037233385852487628050223675850848271160282213581167049723604836235948458767886554600434923829405104011295471899655729427673261260467937529564353340075204777559076484680943954378855989335962018753424216107532767298959688458171760786630327235969964540865727038436372010423835245588382329290538657966605841498051708698013955261446800464595042353979553591159352532975363951293975819130814395678820859248120342130061779784922195704142040362111734280719805118048186087367898184560828656907461940731685993439887337693425487705339767662713640624810938600472445552031760639833498222170102015768184639154395423330753799757997293001394838091590930350660013865072463079999390561835250776358050560115694697441376311751608940086921245563892115647514538548738130366)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10304702164991035805212681543063042,297423351251352848142472708,309521760131583148199024139,421299188653489171395685154418408274820827811202294466679324153357,20771713134087214659384079620970001,37635789863667294770709,309521760131563356989199895,36306507388855183971865,297423794045288006176937498,6277847120962875437420539428096840324767660791451629262367,6277847120229805319475704443861408830296691985496719889956,766338759793677407162561567699353835887399178480260645,2466271568626570575564973413926,165508358440621089361813758476310418983,6277865080991121187553775503628828366990618588292666758696,6277847120231277190437543805315619551115158569119645046319,51428123614927877055220020834412048373871249505281200851654194,766338759793857078910832984047316839735695337034487348,25680714304861597832758,766338759303180794846581189763961483806523392697701944,6277847108904015080257487331789099097452331087430791075388,766338758411031204853662932924139302983200765109474881,2436525943521749829172438275650,766340221295314738065479771389024026408212089638622795,309522350373304133230171724,2139382855178772791505962833486,2337458099824475636768634410575,2377054044537694143155753457232,281713809660911340265543249,25533338594227804313171,2139420334093258523610739643988,2228552016921805903403476588117,170161387176995477069626962895728023129,295005647204103770776639070,51427363335488755780818778544591374960796827192416343688615520,284125314881608709078586977,227304768017763046341252707,264782501767774641478080101,2268154009510857614275298367079,2436545286334863663240038782568,27585225986602111447124855753578090,24501794604991983818438259325310572,281709381649664939238495854,307104349142302925967627887,2525695103493445145635467236976,3451282953047452612598547802192409235234825641264339844233525059786353,226094366260204621716723315,223678285760878498477250164,10385851600772502340019491095221880,766333278315266992409243100789175498702986795896149628,36601078573765005842046,2268149173217337386396398392959,308312391193681833672283776,243021246520722781740603010,295005647150023189973276292,299841940562136063666427527,20284826335851861729320266833139336,36602663981589582616202,227305210955804592599897740,37487243005998113789582,227305210955813388692919952,5709682301696517132684382637595283649372755606,6277847115846772278444835050704579561847104449138889463448,308303831273912289031689882,766335471191985960645689377995542664303033828706228047,766340949726834124133332520867427361823165209977952114,766340949726834124133332471337736532211807922265921408,766340952224539365105183858358888656060723810710984651,766340952447546817090490089774245838787207425770788830,20771713132869729046107292707887076,766340949726834124133332471335314548213568024685713403,37634745028553745438718,10973268019690984247164063143082007574753318911]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2349553448078100750752651795308760543150530684519429162144384811881904992609279241431485793141325640766885387881509096588625284003866644147575155544177664164188837605383592426894238707502850597576659783824439045478634814923662974545355150594681990837757519709154857638694533920258048615989290769421675460581451832566905737370716997270467737655613029715273366356468444037658312516187677790882949418443069389107867097023515352241091649797331380050741301585351094862100196416598673898434404133434482179705123806836692064072511247625260589342469520715208067063061450551514456277957436457251138455355296797684412781012849061795052927127818036049837244738772531709398767082564281789186653638937055596259480741154156960434357778685934723912253331865358711737163470823111849089963579061854729289977090042386951434715060255966473125277228799432100991443847767879872498895844364554379862941436507903995297001204749515442001487092877856534099100711374102503637309159058649092155103932249201460849973030429309414907043461175919264379917677402917828421715515116852641872840717607556410347190530572891814535073310769064111635654242756292012140965411074131345706877724476246685810737859184830475955361884259212316914938110606276469274573557471133675658484421816314408194100633221313245221046293284005138259351343565032593328558674824711809244674136266580715780576164009572814769780994831124418707061191531170354662866416008770259916685580165070894333400392614679535974148337597634519710584133985078202478200967921695665651986225862345464534066324244803497574782341249801854694978219263543796069057103476672303282171844555492651634819959569958601145705772132040951256728797091610066859987109941898183111000374151412821245967773263033712536701407168554314496305842591631693737524092708559215581618549803249003009352614606949839472146040299110748762663447595566438205388382588460815897133441724330589454076992367119521770973226222272188679158049996428927678259671118419333488614112622376060021921313248565150750852090638321747854339579884862754992980536628927131074555837546477610360503127548884721089334078203049443917545105499705510270817290042375105580586406047803031394101060953862186823177188549493547858023369225041077861362935011650095449370886869547726550990498766398533226295432027239304273647160550066480050170877867377195727189566938424776725596691842115115998066400345748471285886867701908938871875102224578473480840451004299682134734531223796944203028481947498404579099954980178456894320640475131213310058442902498970950593415527030250824346559931843037534889287520761259701964305226698544457597123818814497143412064880198499376122047643183795669418965200970331342153267404613508567241264180948953757837902581804824401907131485510160615630093256266363416849274750575697610348826368764914245338398519347964962180252687243362778754394694644925909005160278338877377227022304118973156185844662992028176018855595352425032416590524115621824636770838408524017010343002540533177726650498452248172913563629545605195227988739928198281752390854016133928346787183037213932750651914536961500349895579012212)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [766340952269140855502245104648006493096020272955660358,304682366351142062699190362,37634745028553745438819,93547479476040947501061266847505396831995620104343,11419370021325858296950645317663469123910637815,37488324131611509561599,6277799224630012708611435096619038011403735003876356921600,93544669299027679888607731082520553681607718213889,4594082886394812674,766332913162843333597336841221662551019748708201142532,290175846667452898950387973,37783417958408547637510,35126834603619243170055,309522349994931395518699784,6277676489913423901873464666679068069971584753260589095177,37634745028553745963274,295004614078322860752017675,272039746358481350119561484,272041074776381591135361293,309522645611327484350404878,308312390563164690628417807,259946208121428378947197202,279289021235282238562310419,291384329711228145885452566,2387033729982662171969127094551,2169124850849731419436969728280,6277775275366941997617325576342807337770222812619246803225,6277700436617885400423524727361451101500236717596050069788,3783298311641415384663353432349,2990941722028486155076035451167,51427927419575666637468241893882599301955948053377624007121184,29856964834787577992600495460948257,10304553583165017636569135665092898,20608176124192823071773857920719139,51427706680340789057764822039286949470755061265179106241550628,6277676489913423901876123690657350684875645113878569163046,37045548195469024041256,37488324114002409986355,307103760846235939496827188,461847149182795861154797878,421299187868695794315544948815284915034958239417042180577475041591,6277787250912339585162110609351059744970477762849900206392,307104350925728376260303162,51428221703620860933769063281515108711075441581292260687223099,309521759915322405422930236,1862074615858022673997233527102,421296977789434534832156326862789528616174358742677717730400278847,265991427046897935565855041,17850550900179861893186884204632387,299849024472130763049441608,35421207768704862427473,2436488466673623688094765652306,28336937351888429029716,1822460533715320677875035838805,299841940598147285410945366,51427804819928012014019262973202136852830657517309756611893592,766332912582887842830235103317095659843929907624548697,36601583168240442186076,766340220849457727771655784839773829955000668683376990,232140323776226381211769184,227304768017760847317997921,2505885649293406934004113480034,2337458098201018027696659274084,309522645737445878182713702,421299188408250972740710787277248326978499337015333600993555650919,295005647258153567937763688,51427265279720844825430393670442230585104220725966096085424491,37634727007558166059372,309522645737434879845341549,766333277378477800394168452559584384901446816176150897,36601799402618561010037,23319278795876943829371,33059411971728812841342,766340220983104305286051047407523970591335139671153033,51426725805370768604174649791492353007151236236893674137852300,766317930897634753646825495926739842518638982579231172,253902021745186611139287508,6277859073851518637521907535470349222299591554605574920703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4468042276665683770801196527058993132062785046403942559238943241474800031249074252807893883617795556054308847567333294434629634750597204611792994272618603460366416821368511176617508169497767150628215453097452726444978851753515338626968583857877975759199799640710472011435050068571634170657971900320512035038167407579677979187548908196779655745562202063703725169310000516758181294517175972034422275682940725484405598865503362699768163214526883938434236788293901767402881107257247984686146519667763022687662332400495279879397747235934846973267009770024979521514786247620727821283747565316145728434536842300172975872282334569289747255726852164052917837428024999029662423694305133104382192657562048927220714732280399341315480802440355501502765723179005922704237200679117378591108041062782074243562800135066584298288499115799963317700746652414998194244555302126993279651000139263155116705599872227568106183648429890745990265129999980519561482617172432104347255226178195915257384717443457897803667696639024440113431553935223860430646164019484819463840586290977350527897261351144924866299274085196341464772669607307444297796501667539515404152520471221071422828243089147224634245726986351513799193099295911239541255738247697595574736373007260018481829582346345446018629507036160800987717331491248688202378085277561420400254001981402948478324491959524059528334489249784581425203967532459685453024249029239619826104586306258295426096329033460157111160998824581895265382600885570395925595897532350653168195913708298074068515540589137399268496608465916434839936515828183010591716848280137526412392471261587937017974830872615516730805798068512733385841652110473363557103237901045319123935030733145338319681217921486330701045200988182040148969867965985180279421183844187085614167114608744128216932674753071952471072684153437220334334779113506645476422451032883828372643579740032251213700613252390102524156300293117073011753754154488414237736141530351831483703421796088031578957202541050985571038697044211316252481688791049210316185281669721981027753493344919394087784948203427135807183234813013347821658675108857719481049824049206091455377204852805479888696004756205686581276100098821247772237168228965718413814192103080603674884327027259280614695314619847136947831480974368000952817223844624203599458186108451867177123689555545734126035835476491650503275816601456680015207358444834618090242858447156795015554432578169563432338255814123215635616362912349809518255913539572316816055831594592456131319294796801092615565211902213573537376824414814986580231894646696762621659862796317583912364701597419055792410730686224169926103079801162265769008973794502470700718869483959214543535527389855405421643545118415163055309585189989686477067206650950406665308910348300289186923813450803626858886742428976708567028639512075141409264283850426628517614225131445676911935766494589724989080940395478984422920616079308854630580632618178842424232394847669233795720179223409868023715112206303776697586591630844835171749173264453670574004601492708306698027982307455427056310037970438805830989378434938182020064672107197763151413040243302210032570851032633745453286517816631265813992866662585621097)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5709682301696517132684382194459028742048717343,5709682301696517132684382194459074923416295968,3179184777706134175465432160801,3451282950234232035550924771778733555620461972895039330060341112871461,37487243104964090763823,270825949751560991858006577,163512407106055497606972960848680131122,24502408684908899884795727566805555,11419359132290116826919815080188076020798462531,6277772272346274280535788689636197385953546292119681243718,6277847120962875437420539428106760771814377964512818371145,309521760077484977357625936,2535609513438380717723344640619,51428123608937181843925876342259200517929022601682931204627053,6277775265501627534224965495420208076225430281489543993977,6277847116210675816815721337532975752062037219776432315002,2466199027616472814692344633984,421299188653453252799937066146089000783644792098108984039772134090,51428270755453713995155026335007479774557167084238273185717064,766338759615467450876200203961277335535590403070106442,85080896283817784868445319669868370764,3793203037191682791815397776205,1355845140529606680952472286009100484778832,766340952269407639536448281237780712857385212948388706,93547211801764350684763382222926129175746967903131,93547479214701431168619691279773809520757209176992,301050276284162521898818473,301050276356224514788039601,16633437962909297283839195769576373,1045472393785781678769612645433481388989366,421300393955117050413385010739378831955273905123117865697495358397,766338759793677407162561567704191310125177037052550086,2476107384224474260752938998738,296214573077765996479421396,766338757474378127778955215340178287344469381757639664,421299187329245390943829836661359344861832288097718086742005095423]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1443060010881784783397994268388956642306257234853093231270928171145206930511648456553213724685477132988406827648074279136389009158324394860452085789769083844968743749074594923466704708712909100707738955215715405895944244232319793412059360302684637662168640051850580627184798876178626946893495940338825303107673053555007751088054173164925027035089395033717440473530403835387141808857476190730809890605210578632940815190431003013933884377877137245154190707592900148850889024318118307048200896020129674288914459016565211246938044203786051601605885472852415466922696205220585512504932332523107204606076661593791623763507381110578979300314909453086988302799033199239950234795382252664961226144451851471820237721539030451375445230249385412401344249596601050017586044445550022994141356884302767274748394073126556485340107131857180164751719254405369984585276421376775305686164044855412665975749908049149387965968730944685084361655415660247266080441415389540363766893807443654565141565419732867170666475573387785336559163538634106461786977085646514475752267155449791253917918087455270233499216334918387892466412723617686359375121721041712325870323957301128342335513690670589769084557575620245197708883543733400633320329369401875488952888960486374754776262803894399716455188003280393156995300058620360002176664784845185236129614997223535373488753310173370545695421407824965199025642687166670292160299750900776453644059561607394309220350362611470142648769698658773069157031192775448211538330778630620610619612719760089016427110567128737197904677872061434446312871596266723848975530729254652335853345690272275049186675609596551914123587137939309348326932379291534016812467363908236000166374229688947488398822861980879422248517376737284734726438643674473806689450512212144692393918035937041571714940962543079152264839864021543897687985957488416825123210389509024651993177603368128695186994229529336296203460561537386357694472527162259593751344870804720308984814321831040720009015487149307361946230288847550196474791884644199995938833170225757682086278351797315576325228715893958643113912981133761344991218914329909491734783412942439977051635875638118421370437342078074726692755617544864214920344491125417483777884591875173793922473034056933137922806264637314126329579216500182463223570459446710240379664882643934290877482807481375409302110335759317218607776563159754086586855282887817442026694468452115521861908291772515049342840691527082685831516235268710798856627771193979871170827015956845205677766375798837936208742896988503476947979468241368167194706164906856574827774004790634182082590397675444119103812147455208733469323843460578675536426173883962341910227352195223800047160882675808094315655164974741133537969330272926880866675411327153713185242130278323997096438550922810004958820716078128139124775167622530298297862099041609277773384822467826835283009430816113172987146482069944623305873332553280976566954029219673529091636772942879483485659667043733857055802248)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [227305210955813391914638356,309521760077504764539870230,227304768089831635495459863,3451278012516116746323312823381975914159996870836757998899102800550936,257528946850100063522167835,309522350427345129734839326,93547479525041608337676405586231340302170242554911,93546810192345475249925440370750869661187935968293,93547390316616296344448822816952184784785308523558,233954512971094263882655052930997034023,2228539928253725423486414691369,766340221563234053191426730993003507822865593931275312,1862055270388235384555915582514,302259202175839142352952371,2693850619857224027070871641141,309521759915375181712628791,494463352555136346871110712,307093872184388361979370555,295010370147117773816503358,360275537912893099764522047,3451222058932557357987928288152746025722187668509817483295198726462530,3451189148037917379831198992513621350752269769329745712978292371496003,9637098278895606776110932769838824859563294169685974719556,10004897208703420102116936056354958307786147256056172387397,9710658064857169441312133427142098944531349344596920769606,9931337422741857436915735399051743466972447778191359482951,9539018564280189889175998560101264315966050562912357325896,9637098278895606776110932769838884103717649866732107865161,81960117933698417476541940173660006652079958595328461904419914,3451189148037917379831198992535410057032870445970230324273662325365835,28272141500726619175577182147786759486212397480471365709844549734481730637,56377825827973983312974,295005647258153567938288719,2337458097758224101338476223568,308303093241988962637880401,308312980876996044913450067,28558900526089675608296524681813077,2139382853850607218198875577432,2228553225847157128277437029465,10304583293723303614053386203896927,6277847120229805330365405042718258244984512476324627356773,85080896283817785163665322033730821225,19960198792695831695346800077249642,1822460534305670535827316448363,2466271563903627561578576092268,2386991416988733892787251747955,162184315222353895374032518914072779896,1742414550713197021081231941276680074566781,766340952269423973090060486282816848427306591236529282,6277772283674383982374908516633931459609801829922809191555,4129922732009881355041240915076,2179031998088632935745348803717,227305210955793597484276872,2139382855178826834700145499273,3763492480381408787072150281368,304675872592813963555413155,10304702155319186526508251350572249,36749301304219057396954,307092691520710050530139356,307092691520710045159005405,29858014610360514683863530969996526,28558900523671824005078462306884847,301050276284162521898294512,4107678717906164984,252573441568105699873661650736127024408,766317930897634753646987755207195833178579933441957164,2436554964677522463775326412077,6277802215958667343376642657936163320858161575768804957487,33207976850400554949936,31731696813386354171185,264782354121709476276444466,227303882646116099047169331,93547479525074174748101596830635952244389848685876,2030448970081701328593651604789,305890112173789270858407222,6277847120231589580557357951935937563223757641786328489271,301049538270257989645081912,6277742343715923440604296102348905100720730069066988264761,259946060457416992473521467,295004613916182279050861884,766339855741499443751505235330692626485979731549625661,1257880076069948437562737532222,6277796225627537726777932296643673679041383773449668140351,1257883702847082958498436783424,165508440006055502898292060618570374466,231611346983840272724658268262105277572974685444732381993692874693547031665987,766338759660052607719649245198104301203459603764223300,299841940561927152966868293,9168609895973645505203130618912071,51428123608940470222484644304261102535440817044505759206219083,3763488853160777663870545042764,2268149173217337386396398951757,37192960029470453767505,309522645611318701143825747,51427829291956679741888246748116291126837808321004740711685461,33060024428309432409431,766333277378477800394168452563211162360290703700270428,307103759981399656179080543,3451291179967588421155256809056074820248711376180862666869412654882147,20284756965271809218648416914840933,51428148107899131558590879636871775513984799219381579543879016,6277847111461732148567361561138113697578916965274696949097,290170533644843099149213041,110348280337824833009084591246181799307020939500916,290167730046105242083794294,286548627387671304760991095,11419027014041464830145057368277643273138740623,2070083603224908504726619168144,766340221518501861799057419147506738745198608026836369,696982702600533162113296851814684260572563,295011107998866309462498708,766334374129192001003200534309237942204953035808316821,232139142824168157881965975,154206675261193696308501428277889605016,295005647204103772118818201,2456305175609279303395256868250,2297839181240535336194228264347,51427657640483481349321353906432079644365986067151701245566364,309521760131525973862292894,2416686262338794028548527791519,2416686262338794028548527594913,85080734143396498348309954738367798691,6277676489913423901880775988612884910898288185800608062887,290167877674017455007473065,290175256371651340632726955,15416493386689754300513593473179054,37488107835667181903281,421297580930651535325269406853192573872353300248231228214489783746,3451282950435638741486670271333635401919498134247257305788594949332419,2139382855178826843498389609925,299849024472060377393962439,51428123549059458112071186608983306474712938147474504878005708,270827721035500162018745813,301050276302181319259102681,307095495623939045312994779,6277676489913423901881440846069026926999193152073894338016,1393924196049983499772976097317310810168806,6277865082452845832336663728063928556889628091563659107815,231612341010570328590357984693866256875536615578720266729083458113912194866673,3783299521305122776650426031603,309522645683363088960822773,309522350517465499452087798,328834907061401578908130808,270830672514492581113634298,3819448341754453500,290168910637725959495097854,2495919259523102719837941931519]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5090566143942421323613420212003602717760380143969741799075189118170899804739446446944686437560014102466118380220974754236341409739484983083638027521116798985672164626200189538897644271465233957451969903738134019071307670785249980003953972115727761680972985577758650887104746318801074366395164889633773177773296377082154433367911613517050757407333990319045530430517921860751035293564111204449813113454007707914116285129953345532598293855113956869398990388649726359424660181322892991711416372213564332021580957660365128710522924776371745670845718883443663692615068507875132988361793026763756568105121844947582608640502804148807193474587627213833125664897575314619299225833097561643121797386556024325103328858301047991045530118908661415587293797142639995426546972426947108602890005746907643648504054076836887572983590474165679896381915844655974101772120091815178670156191725734238189577333644170037926057502977448776279414652372810472474113784944746338381757540546987063446990759689342765539343155778866934642478379226909829659437768515755627538029658968066501569106764279178305491558055872389315566736084236826220390565389813922560943005373950816004321965932533087436326853880404926524025468205479935430184877893077774742023781369021289937926259828392063201617186098335040724382055738376530511457203355693709658810507583140510364655893272453597296652827187903487589284805704376511629593923595304356867804894023559553553100539103370455643124581209746302648174675217766158888531762484185914078026027166373556977385832712529692086543883072229908480016270775029552090975176728163392193625681092834712408568291814877616810878367795251369892587030639424778808345683736547141044147270539212335780075057838723157263448011234476452104175181378233524575856171027130298629735427494664042968541645934243099029081016134569478841468392114896026463962797211878516093015962643594244198811611401937567726670537184569946488368631104376620247578817632614402142684168839289762472612304934513692902043865201153923265557530294496983754582911564886410555489047700059164680271782426582395456302115049390639627537410068388197817322237856448400024516192866630977729768069845982412293548895625113426222272866550114154754657925489034016805232344557255849816464321471464708143700117777309557412135406121190052969988644827016885198530914213385156364242668539050752141186809029459317757821719081497856920503565867358092695250908429157861355889851449164005892244493484861228863673942578283737319015335933829685625553134412246841861327638021708378938970838749374912058433510132811051428392562561026100184646401887574891389985474238953825714769889575536342619645422829118203336987688118272315493776614947872607733598505608918748065924971365853180678287336037322094351025172024228803246511885834291815151902210798780686973655687341182887998294947128721908290816101334516916257971608531024922952622602434562509934652198527504476426664861577369206382171999133599891894400616865915886130251465830231705536832443396130499152004030566578475076989935829192247492416682759286297390261556384948038070082962450409684351146892014930256987436564858845900638712451041841583945076104061976412325324511989670092625263953554079924415074299535598743256887655011933976414376453842274541160281757480646823621035828025106661169915813756835656198441485244589217561384391657727391437484488681817459494661456568148763063158246354000768398738369658823435769368236085139764572002493319458382347222608264970259309163258009323090114066952720596483515407472653567611804326607086555137667722560585928449562605742435682826967147638721)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [766340952447857157267659146492178778953228501587992075,297423793991242609478180365,85080734143383199721626390246577937940,32026880723170248695356,163512407106055497607063043837954629201,93547479481510056414246764012086579650761835552368,6277802213400682551789510775674126568418435789726382694001,1897362868478505389978080824968796447608421080115978889117917563137789836982722193,309521759861241826231230100,19797890041791246993900453969010325,2466271569954772120498770583190,6277676489913423901873464342160474512269849564391110811289,766334374842892070606370765054196427477652174240358042,1822468994867730253194719403675,279289906697023172663287453,301050276356220110299242143,17039076246625870066642097822867104,227305653713693358209015458,301050276248127125394169507,37783526022810445782693,51428123614927877055220020834412038467933083583009743309250241,6277847110000275112726855704180711936299179242341776367306,18824057038719933631408865756585758,11419206685789736246488183340789993998963318563,903974209010588070967430214778590519933714138139238181,2179031998089119331102979890982,3451282947622957713630065574023049809081121414301327398652704210689832,11419027014041464830154729217736562060660449073,494463352555142944209477429,20284727257128865654763462301916984,139589106786703696847567753974044715913212433768250,6277784244967687295292494857730178238665855321352399364062,51428221706609266406701427023430854695633996769846075642486783]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 71873404819241457169541999983593953416560506594863712760161432511620201695343380443920656114760631921870605653454477741971117420404127365323172696216137879548529029214816735394287113923321492526958172361552664826717682052126318092653986048132141716989835154927281193967436552810672566862330588515940773876456583294711504823308990842741605122850411334671596214614999601890554105548465644817763937376846142485276449772710329611140333238186068382147816023703625287241353402841751830502652343493251966637742413095482056751282658167939540184385564011840966143517978478774313567668525602728260499143909537851741401902236769446488549520315267457345180000623428880836432925674874545621911985241091655366942463838626801631703022110901290705943984699068119726459115542374116516048683577919424745944612281230954079039249277907776257086062150850811614743811678738427816798904631089339991325552741171593094339392154030709528125568969783746648978427130173325478733881926437914621800639598039356241974469832690303870188175277879911245220206162884591376211079309626339252466403628621601482710653749144362389297628986338984556275024504780128097557278346809171818671776856729953010392113658339416375597064979966534611047140754489218602953519254849810348342760757982101485185739464360851283563245639012267662502421573536386523606649591231075243198685646577137526532672348518454423307739403614793711739402852997611805000289930244665350341474370302785504100658630685984734472697872632608152753662459352876604354633416557775597839833348775588091813651918033029291113279329824247996258367113626460471108801478428120532262064063843100723759697206127285771719653194628149485147925613046074664705169139922274495894606207450343199698596982231948753374204988168008289422912600536764675063352671050040183683939905316218767766507069829595889656681772114090209266183421801819219420409058394209095369504981744814914258813020170279024730498933524585165841706082172349196612099303415099129231272714021761431204939658602052381113628653601951542020672602692385534076641384890500547974700346865312157643643003753068577343210702548804625687661870315822480613123308457389971691741530901642967981030129116556562600025843564785368978928660559676335552119886097163242310613896977662069785789364499016278823181962205629086964290980649670396552620464426015428532947737903057288697760622787688501021793072722162736281261351356292027758140135938422742085845265937906226204223184605325320049726349978802186850430549821654472880938576986468459204872510300423540510087416690748935700481011706059591125482865809521358847928822966250582805768509124332036595906106476932569558084394704024642453859354949103792039680180452584960597067885464589438051368517964076011643580305524358822395172166000033179595012135903308255975393160006883544995958418515484844733936965477191449392837933130145556796974739071151072121123698177766589635694605205761290838880365160177819665422805611079731648035339032882287507270544627665846058366310110956716237408825454646648)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1393924196049983499773418999319064934228011,85080896155065975120181635654026567726,421299187329245390943829836663353673752217456005693391243465596979,51428123608937545747339020659063231045489622774858478169497653,2525623776427347999349089083473,93546810192345475249925454879632186942964962304086,37634745028553745440859,1393964737828383401723610167196761837674608,766317930897634753646663117690386884391088595113582706,6277676489913423907327288269318382125638763178816250978419,200723731946773708741708341159437508729,11419027014041464830140219893426986631146217614,11419370021325858296950645317663475720980406601,3793161928547610526921206997358,1393924196049983499772976097317310810169744,93544669299027679888508681363412099620206371119590,11419310131629280211781077534836226563587318247,93544669299027679888627538123147768657527368294894,421299188138415009507941382432529983298101370071749641972557783551]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 31257128000942984936705482433908525353658402504499098753335613050962499625940828033700534324001050311120597186853654803043077198230354991117298287135572155224279758530761697019398272936557165200064421744913742502151353663897640449375491703769632708119469520073137617604941224663747901963828848458848681334033830396339291545937370782827772820648157712753782906514282489803914194105604719505582704363967318358257966164136527412832279273515730218609774345679484302217246485519411444996313189441125811929996630662421959985373781808171506869268215877847563643181234006409206192915775834144699939259930122640568412519229259979492647868869555845377583734561777055298078142935661311602380855480051335259106388151426680090863120615815142691403775990707104342367670935538992990836857486525574733849010884005051521383101009860209234194713107451113256357473017104888700347510377032703609819852396980044007936571641080288163648475138770082428106590547159827432090347481814492356491636259514033881206714442397817695073939644167467847467707855788691518084658645380150025916786875243768490298969767915639533516985109782299084250857937908852865228179749221812222433804360373294094198045089195592856460349011737494634305610649527043030907645595653135373568689272358990288763567414303871114199245108162806683196983493924304160920841122138110348464282014208137941782436267714783289118075345505358963878248991547286452997677027308872650030808718525789334214878057528292023748293734830679279971053568853974963109276018609666627904025388449464957490850871575038733112049343230439808739980037073875782422460844068684445410874993822892846670845124798480856197699073666273140866114410875742015183011047608647409239305123992069363139862409648977238807483715269969691719311452394855608775040275062912939837629833995195417068310680932245996594067902197810514884382336188789453104624570023743582619756157246733414545713812697646808440391219430192602923765043097756745890815531875605916523443862303234678299047066128015757042143998874862968520889260423959293392968485909591215575589122876663574342069615922040749177017479947836939834204156856066735546828777099245008912106398549358837949186529255946847390617610203932343333967308143902477459071682943292228475653038657795776769599587148192049758340902596471830343073043608024380688337633016764138094010827246207125641441355436823271941597975416134294094820218207616158587181852308294651320183125969927765295302935359779380606272233088776510472416378957256179625404050837088414758648101963582250405163197023061082409114336675252350441108693603262039609085783312057790193785467671243016441431513464009850681973937329976118522304051621791787809364080517367048707852728888283167334704591460840109269281753111178007456169906523649716730003531523998888084793841790858619100319651679248409073616838028748523557833362862693706483253089087210309202663387132025657156987397284609281099048465666531803856)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393964737828383401723610167196761837675056,11419370021325858296950646203323419016734057022,93546676589332744127044064750785993998124759523903,11419027014041464830154728774942646697593283136,93544669299027679888627538124330161913813362156097,766334007594056802344471013750391735868783707154686530,766334007594056802344471073172723285382552652831138371,766334007594056802344471073172723285256414479869420100,93546587184894819252859079353366199205299557376581,766317930897634753647231154030796704001177047960789574,766334007594056802344471073171513621567036902312649287,6277808190210513324805907031430949153853871514515035005512,93546676387874284066186600829914636771196740706889,11419027014041464830149893071520046604539535946,93544669299027679888627538124330270052980977181259,11419027014041464830140221074775431991772193356,11419228463861219186549844553970954269061685837,93546855038866426073858739350318970621006502568526,11419293798075668006734830702559259480007516751,11419027014041464830149893957179961312990863952,11419261130968443596642337333153230492200739409,93544669299027679888587926461514964802225831289426,93546676387874284066186593576064499120648301716051,93546676387874284066186593576064354970275853771348,93546855038850475337909320359844124936283138433621,93546855038870413757846094097937682042187343602262,93546676622015802087403576233744801996297871958615,11419097795432321546179874617977550097620542040,11419027014041464830140219893787441730594153049,11419027014041464830147475515244921695935799898,11419027014041464830142639516710471608827257435,93544669299027679888568119420886506839402874282588,1393964737828383401723610167196761837675101,11419027014041464830140219893859516916818125406,1393964737828383401723610167196761837675104,11419027014041464830140221074667292824157168225,93544669299027679888568117002296889723421690569314,766333278092101646747148393087517115532900265838912102,9637098278895606776110932769838824859563402291264624927336,93546855033397317160673240974745716625796970717801,93544669299027679888508681371677826447805928317546,766329989668816161818521188513572067350809316978729579,93546721223506199148649859305181347293020883919468,766317930897634753647393403399268866731358785839178349,93546587184893489943694035895672001707821355115119,766331450546032627162581944236614926110983367781917296,93544669299027679888508691043673868340346786030193,766328161587507478732798189096659191005430893512106610,93544669299027679888568117002149315770832014156403,93546631786383887004940316549256907729106529297014,11419342798736504621873569133354824475277140599,766329989044395296259663740550571955716668388950811256,93546631786383887004940308086038300690142203355770,93544669299027679888508691043674697002678222201467,766340584351424791407602920423781908004574441158091388,766340584351424791407602920423781908365014145294541437,93544669299027679888508691043674697002678222201470,6277811192865805632554717620619659606719326030606737220223,6277850110827530707835800736883205241280916056426656703104,766339124856876307108862394639063139804799323294016129,93546542648739965868428766181442208682838177751682,93547479214701431168619697325288567537198836359811,93544669299027679969776998087265540912894904246916,93546587184893489943694025014601755393419191394949,93547479329042288385733773726528294608365191307910,421287737797597336405175658265822918733562423134859060836185547641,421287737797597336405175658268481699283299994564525613714057077626,3451189148037917379831198992535402080528803474709534277594066312569723,9612578350241752554377199217404474320486067643725777216380,10004897208703420102116936056354958307786111185474221777789,9710658064857169441312133427142098944531313274014970159998,9539018564280189889175998560101264315966014492330406716288,9637098278895606776110932769838884103717613796150157255553,81960117933698417476541940173660006652079958595282278926263170,10004897208703420102116936056354983699507895660193468654468,421287737797597336405175658268482672977645317816380385618832925573,3451189148037917379831198992649750913844286799396910054224922777232263,18335834981679279125389855346885176826441289738111777076753398862448955428246823412616,2238261106162021377611066326524068340338319458289330088014994819640769712155468681,766340584351424791407603039270861382679539346024702858,1257883702847407281449993216908,421287737797597336405175658272470925030942219737974351167751463822,2228558062140731399352670102415,51427534974989332760370920661552383537911684323917067290289043,766335834471103465973118877303619307051211595250541462,6277847115846772403671404614770758861830256771368832344987,301049538270257990450389916,6277772282576964153260874824707562553749167980305907590048,6277796217589100310049866288809582023099206779249041482658,37783454024602115384227,2139382857244862179753859851172,766333278002898665953025900521373799504260875509179301,766336930597331464150388679518743708609329670464611238,309521760167592153471820712,766331816322898932263365752666832991189506161013826473,766331816322898932263365752666832991189475374688248746,766331816322898932263365752666832991297614542303273899,93544669299027679888528502920004938239934559364013,766335469095694133247389207526867401374414563205063598,308303683645916501410685871,3644649025913053013596536546224,3486192698523052831414101713841,19960010633063415109118804873716658,6277847120231634002360720295285895004711001203768869397427,85080896313541645765783302704748045236,766317930897634753646663117748422408074972827131192246,766338392098968795053225614892906056481653968011142077,51427927359698673745760424976076884423229456970739987460268991,766317930897634753646663167319222176348062615116063686,6277676489913423901881440602610777368982314041920424649671,766340949726834124133332471341363309976938365893092297,6277847101230105622765200718349223818531029643344475464651,51427902773919140573696920682744931878092679559458977668670449,853412745201663586904353541828142620872128540874125119415739684366757707319364472413008149477085726647295]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 959065862977229990556908521684059169970476279757510317172211942816661501084331128717256032878907670021337703779114472495162973588751712963136981190395823449288623228653403812444783193551742494891319830594384642209411718051251209859435466482779352717063523957060264368495240865237382823994566028514079317444279420798587437856358168116799539625967813920865373946576029989039188882820484998630529788610488640295553862283796494850122240996546848166016417921364471856789104493072728714001371206518053839200574425433934679540093426012414003277741068772787241802361676203984288598377540922838389348071205264523500261292889653994951222210517037894438334742726092378967591892033318554910800839719684083558237006601062591920855637882920703207855551101316111967823297165475010035578955431047987452958561324000411550565051521529369972715635000924845495951231470871704544892395910776048115573108882897694884456568094356582908173404261172109138790880196050230884060615473659572462124884462726323707024674457571499709184227565767550923665917880323453686661514887707773993969974091595124362868398855208783806394172443922846728393584477377030385080199808893236598877391794698078270083470191273367022454874265992686269757652538550312722022551185707864451314302926418595055127246132182818064602060950087809713879407067373550472176929402915382351654313726892658345600472664412624015300681955669275402672668808610377855760140897456547688606292745235348939268332790321551742668663854348426220803952317095051726900518448074203014231983511133807194222712939564183287582047930258953045070795329397389975870639531136927115306180325489091094509408502479226179936739527243795264330622616137030220752702984577458490476257183202047044643669640022072166455414815752773783549629546534693673715962244518334157030881731587533217071701140739074070430923291055912055909782852769975138405435058803541559329340730199165484200551266232722699505775836859416293706977772778067297043449255861974157522258079122189824165172247760510239007981828914803832366083474719068043435539664802840274095237979393724400916812272177948595818846968462541590742602750311559210955968632769963912994959020863478289763706070824012701641754726307733941739040980014715346647824577249839854794096725059125732797764354930926586427747202885924371496347053683482139720890452449069550214646885638663214636936429593563768652434598116002108724553824246701361081222879051932676689260202295871445603404955157364581711580465858145298131327881348526139517995686013293047271161376860984958536131147618853168789985012657231304344950660281116041130613582729063961558711509782488113190479319561938049483796846111978506364803816430025528778808749457733654579072536532992011636888691150798556387544262290185307434786752211610819471977655439282570701088757395249028683122509322726689271615810560570046678957105013180551632163147945560390352428111734662850393807235163069343157781113198624688430304210540170167377197027762801669618641256196112600816043518910964307125247960630421483791847156479891846429324882416254451794026850643346470703817315924681733363593389001150827930654460631894295043068329747211991479658799490691564140803439796872325712427372327733328361479015736823491767187482768347163479914392945342619015504865849362113070348292835170126478555141621841219958012957634267642203891303012994511108518248928871444063245173632)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766317930897634753646663167319222176347904281951872031,93547479214701431168619686443037513394112775463969,6277808190210513324805907031430949153853871331992614118434,3783299521305122719464814519332,6277739347637388489954847397073877311973834428050683733030,766317930897634753647636792310885909227345551339824169,766331816322898932263365752666832991189308245431034924,93547122446337056181690384448461214358307295470643,766340584351424791407602920414105925412122633372967988,28272141500726619175577182147162311406039878929928649335753830729834341432,766333278002964002826011881545613109628390426576954425,1862087911828140880508190336058,766317930897634753646663167319222176510033868537209921,766335836478333872700472707588243453396377277765526595,766336930597331464150388679518743708501023373592372294,6277847115115664762193740924228621043151729201237353309257,6277847115116199980078505659184017900390272761913496839242,9546235124688926143965073304983049401506280451932238801775596360774130823831721857646340543685710,6277823155987279593251789437153726602615521974386691548239,51427927293847794427924108239900005586215099943426717128205392,51428001000299829846275234606907168357598440243259175859397718,3451269778564719672963516782203622536929682597520192337458313037096024,3451189148037917382829470538532216518269767458681354445748308949607516,36749301304219056874590,28272909954654937447988668588382717890754916528627441760516756637316555874,6277847116212326213521200718571796940341478745563737629796,6277847115115664647856207101632458065115805531978295682149,307104349664727064778843239,421300192867131271399365163751743645596919294545820126600161010792,304684727138066730312475754,766338759303180794846581189763961483806354064417236077,3451258266662173469916410657020911235879012762268561366620676203750512,304677643984659205938881650,299841940706200692461282424,766335836299906133040744782394296051240314752552150137,766338392098968795053225614896532833940471467256194171,302259497341767511475594364,766333278315266992409243100789175203338688928614196350,51428123617916646431690755462777119725608183096514187111965828,766338758411031204853662942844586349700167114622772366,297423793991242603572077711,6277847115116021595894988897138947276300066450654614529169,51428270698574993719591187407954907389411493241129998958732434,6277739347637388489954847397073877312564184281604917830804,51427412438203787453850327394588967185032076636894620955190423,23204334446100956482164211436692651,766317930897634753646663167319223209671817184347956523,766334007594056802344471003840826644913715772411749676,3451251684643919665163588182927896443093278689000310789225995612464435,766336930597331464150307530058779592458378965949883701,93546810192345475249925440370750653367456053339447,20609394366009710620387681975117112,2228553225847373309856448685369,766330353839963475087175583766472459533695935319516476,766340584351424791407603039270861382679539346025227588,257532193476997654453527877,6277862067006871891211083124032355742156862391487946827079,217629966953473944232961353,766338759660052607719649245198102530099635839718139239,3763492480381408793662777599337,766333278136817474678032235533566145207750770235286890,51427927380658434280543645216905187863048712922808375290635631,93544669299027679888508681371529874005927085745520,10304702135972683361238519361873266,421299188530808698314986533010356613410946129016862944517076297075,691536856232048327217488581724272520570229,6277832135453339354319984062617548460042040829719887488374,93544669299027679888508681371528667012635890034039,51426725805370768604207320222354650122467676827830738327315836,2387028893689268060276178298238,6277676489913423901873464666679076533928025387834323248511,11419337354218633886858154604804821105044235652,51428123578998684706615474379579478940252974255262291478193549,766317930897634754312413108909758458640153301008917902,6277730368171328728887317953634265103721005270780712592791,3451189148037917379831198992638863208872434156611538231668376450901401,51427755753133402653934004668506818509112877046329623167903170,6277847120962875437420539428096840324767660622123348796868,51427902878681039483836650536211338588427929467496035557254611,51428123555045768818578564961702101695545652991020514900125152,421299188604437326849674033062615606739497628674759004476845008364,6277847101230105622765200718309609724433360124257216800238,853412745201663586904353541828142620872133482410017981617729271394261160706243203795649380550051344885247]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 228173644191461786246824958435015850900439956883515012060580238413969939236344899936728713261812348480636614424250190208510744999327778914002602315642501694557745753199872636668038459611960163270947172690237495766358847354657987473989173460347936068876213400427749480496312502949599578042916348949528858447465970464374471441165893639664713826467103697586926356574720960285641189929143447787177314543290869820394782563110852541594722296833768957389566214484437321760623846966608036696895340158415850669243922521530010665455654523964464331264063607752936791947803860752680710387917670714576747476506290668840903877171966621394263646135153870137879161826175937276929302250673213737965743283134131010623683251205962004869774144458812896336271057098699151629975435357563432196974907081153929227246846938938618677780519820865625169902841237513866548028094698140468985963615866563539558200995358744573376336507325468375194184165217729456092493046608023433339189540994963484305515516837574085281902343998526226268678505112838603546302265256441509934293755358178915265138100019907804288993499976945249757148451873305216379731081672657650619607933270263833409940882774195136646724648289330235377751421879480440891903991520849597905379862245372114810192475761620260091926309445103159278812264473045662052528974807142026038927063982487696135706692831499942343768523591227210733003698630775116652904149053314957870420795015426697607324373292626637301671937518464092285372446240414680021578178003961378731568191434004740533226011116492473745791280192138768768271510144864682626155703298187624312603401031974151633232386951837949516281329892051894910641672864194982169901310491024865806636276113263315307088490220769297049749157347136320613071585030074134082055772304112062414076447357463382555258935411844066247280405529554523126171664671299211984436508251823158404831294142454222352226340438278872784267294097031307089622588797212104197052548105642297771162653633889724421442748291066137131418719097068119140430218722154739793292235979116974573020297410882711706066929209406641332475286192603372782760880435674511717378488091786060944097595615666900362752145071795315224526045956603745540757479236647238323084953324853142386524909626343776964570841183837498301528694268695456964553860948889096961545485000443216524503963109264156345636870298387347643809102585905977790388179487918561816553133082972525559914416316261219148854187944868088178480396755537032400852015685074080732811227634284297611075393681451210563369988556294033561550190586688306578387435985901778237903699857627426298110168626121066797949383439899932193312914424098966833663701029445939772958429366370804565582080161285594343453600832961306556279182167358251426666148999496236998666543296631232630438102166240755595564532620833006968970457491005945235038636950296121611505543619557429488881849088412295322696057829946126191968911645322228218127884087759801188404081687050047139814473626264363631858263113652459364427889578766564611001081510414937122611033474321815874643537055584679256452046449011020652422373448063685468372622538271704480079710708923919929123599024072528699190469351434772141491091110451002318847128734427518989902215749496714518981670193)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11419027014041464840060667826380691287232095782,421295371660631731596061319422139002629500011119873024431834277422,766325603959642149652691332650619789059110243895879215,766317930897634753646663127705137818811622625387685563,421296978868443102110570320213835749513052907316395680800726853308,51427853865767976139637118034817308287706337231920376629700285,51427804813938047018178893861787853328200670935247067362371262,766334374619743058497888262398784138120129698333992639,93544669299027679888587924041891627309236994975424,766334373549307288968418351605069661033008346046932673,766334374887352000880255740097212757391910036405757634,766338759303061012794887858585568033150375558179464899,6277865077336965680812944656903068642270264608978558527172,6277865077336787274851356411917936356524083422086510683845,766338758946249089618397888320996540788001774083778246,766334007594056802344471003832359736147005222549726919,28337333719248204768969,421296175252274456447942974895422553476906857975927073804177909451,766340952269140855502245104641960092299652610269652685,1742414550712721594074165112785976624686798,37192905966481296631504,6277676489913423901881441170587578167573668051492009158354,766334374129126664130214553284998336121865745202423507,3451189148037917382829470538532216518269767458681353797229962608256724,421289545700979837002176584890799139969061274204196748675750569685,51426725805370768604185538827396072406455997535684133402191574,766332912449083371639051364467879873657659197222037207,3451291178159684969799663696484214864343608561470109327127649484809944,51427436958132441308072061128709378394403793053928606529758937,421299187942255580277107608568644631613684494211383564969509660378,51427706614489909739928504637360069617244028631418555474388699,6277676489913423901878117532631218599613724911989360436956,3451189148037917379831198992573524341557602408438555556873821521225439,51427534974989332760370914679133897250230036401045937717520096,93547211605759048801142002522561094492522301105891,93544669299027679888508688625823184067724827829991,3451189148037917382829470538526772665256488581655559136128958320617203,766317930897634753646663187127473354425577682188510964,6277700436617796191995553791275323033150713863321729509109,6277847115846950798743957118285860316748414271741463111425,180784175798904427588505267738562012930,766329989713417652215582434796643061120198478363240195,51428123608936084245701689756145027349774803011483395618514694,766339853600606125956143818572903067882740121290614535,6277676489913423901881440602610777368982367920185719138056,421296175105124952971285107601256427405101938094688420882915010313,421299188653432286827083671192435494469674858500906660824138131228,93547434613211034107373403370862539723157353539392,11419370059209180705282764205961824824047576901,231611346970282960275105297764118131228674554251136567282107853308819903227828,11419212130307606981503598311953768747168573394,6277865072219792064288974388024649634202014802722526865401,421299389520729735069387843624531455767169284720316015351409551359]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 166502736335067478995275816347027026056741700615570112414361062095090171464375828600283391631446754873235234125236518408671005375847687810191729948213914613820775951006079194219523722607629932963398470814333105439847913367089257834217178931428646802700677832522383298064088363731947076027800769460577996403851267025123964107253826992295106277996570466597315426318599595948716403189338933970231478197889785386383094359400461171249122363519055720428849412544106931113459800314149843893633415632354755883703111835861765497293914845816217223183783753522345860073760341840454101431080856378726821901078069916092321021565854678662312369058508950694315223793976852972063569564952074315205622032385224646188793953330012556621300816641417538635189102553250566759109547336332431914388196234492351496799369102693204871833358326818614826634198541291518779047644300806770049095476257657518938918725107497540862956381047112832993787894084263631902505605156639138493553232919708960114601726913694857224775087967448948443034263007673104230474324158625050384987267765248879329564066256743076715341402768734605908471133635165539224537812666799303589239723465884953885288798180210769497384916733725401742895571410932087124842755490779812225602605343880816228489614497299796477305722134105891364420628372340298093063422086567041954046158709546847915823072932024437206691827337714786521647179939309518736641035848308829572275262429691072621624029374710496887811175548485394466482163799116073221576629340007969254453526935342891220182731928101610789849139418536791722273393148794693045743531936427054587770100163854755456319272849931910110992887526959522088909851681646288239008341047335005232720873968397297401840409184559682729500260902047937904094918212701095509291898348551331628094325795508173450384286238988605013749916670285871570206615372781788861365352486166444621297693955801362132942056158756201417415349613601128316586318477783352471654634373108229201525180517036459539860467865327986462974305083142130408813796792434506640695468031664779095537886715900139330290185155241867093813983718298168688696368943886387852046915393033209551940311943751689911825620141940897935389973723922554660579643159241075129594122731587101688283267483615090350347239885334723324257346930223486409179552875420998188989363288073651385464462823460719962393285615805414661441485770710163466644249908521578040253442340353841049352655491439066507157186827188075757561274717342117296279797545352197762402008557711038533012114217468252157532112986509878335498774359106939771736098007420483533251252646842287327531693664768069208720934518050789021813904558800703768400655420017495644053870660645078835360740777752976579637144523120395590148943142089884837668243111326530485594733602217966007216386368193429178668261095448569563312233233281329381267110791354897715293685997873809441597946343667157240214135731546029088038385705083005274523393928882539993208973457161351643907267442031548008710516776810500280227780791258228949306219666431675762071108305713320765832338585967966054979584944939000903988111260509967805870172462740071171246245)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419370021325858296950645317663310790746449957,15173064852527202651081277008619562,93544669299027679888508682581192356390216131356715,421296576569853944802492965945310367486839235247674018357631526963,421294165647857081599174090306203343519561175163743746195385493557,766317930897634753646663197035829371860784090977675318,766317930897634753646663127705141952467590793538054205,421296175129659847401905597780872953598508671533210989869176989758,11419027014041464830140219893517058623694710847,766317930897634753646663117690387179538973982184155200,766317930897634753647150014474353049076754567878945012,766317930897634753646663206933304466137453236269099260,6277775274270815769619148387650421169052346961198629267822,93544669299027679888558213480948994355422066780527,93546631786383887004940316549257015868274144323952,766338392098968795053225614886847848976487378236746097,766317930897634753646663117747206988208786525031508449,6277802203899806817427553501151162774464149528763650288102,766317930897634753646663117767758727142235221001513449,11419337354218633886858152833701091902487931370,766338758946249089618397888320996541526592112972540399,421292558709812822608898575574011110107923029323288762807708035583]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 865610338473773658140170209155103547575120562191850342625705345102793693251879757232812421045743487563711085546746993568871467259384350567535656854884459965491585336570784617068716128135334576701182478845443671034898816242533408612755884050800620881762310038076164020417590006057725284819975611816060922702656714875902738380442449671960277714698906941150108940161683459212451180340864288122040003505482118211820224490803652332100427174352282262427160669033452485011573134682259608138897860489824981392128676755116962947728531756126475302572847171824025269351376267811758960697425640612989545482325974078771099685277369237070929159688650910872697526620405790483542915404909303259289002397674932890224267306740437384468504600096658460691150789743301677729765643228253073962727486814396677738344931207426695772745991552768553186076892654459523769645367464097932834931697271335756694061090825247591441149720136290471276063965476172556703114661658347111115030754135332475160880201419291507825823273129935113119179897096078373820554058547204751411865390717217059182419373432410403573995055947682338750620996240580260814889014778785353525237138794173973864511501304308002985768648729247722104850433910156454755288498143516320262975819761457744509211406737346384772646708848372230721267266898744541614726745539868244559983451327647075710709648011588817968433173227416420609412383041170507620273118543710048308691403778631114110779016496262623100876012912636128493636082841987631083767365786058364831693956641051361704406525482884371520619432382394893740572640219144809859707259128950117944985600535705292335277324058823999875402768004454769562615623879404894113168884297216203588844789204931665004215198780246590896849662315660094123438433884779119329467054506640720695436970231333302648788275429385019915690583420144629224025759525625813070162808232266610549684268753020139794720910738098399599607657214719216485718698060575115024688594282541336756893447084915746819157575435269867404349483823743027526505089442544751710795748348171290554984375803623853015678118156978723394834583430017387949941212161552588399807185286044305621934703952907357854445484914031630075799392405288245819777816956415587424717598405216985515342758254669564863724653414185713017939128697482665404841777449232794626172231619030324856133436205011797391035410746872932631333987646673646397498960627103648423305797062320557651821550834113096499302056218102664710001712666827122201166822999234651418860903793320807560714804043244910465934782257607216080031192834683370129931143036801068079085865422785413302309176555300425904186443363726493227797022148547160206421499370514996326733308415440600307696755147753075111589695634591474490865134359587733562232526992028354020972036291193056238392578723072673630167578464537826237064099277242801437499311730353653659627380190033363628)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93544669299027679888508681358689733157129010031203,766338757474378127778955165808064883673356770523490917,11419027014041464830146266294061198318968908394,766327065461279480555609536329407138410518319151327852,93544669299027679888508681371677826260885461805680,11419027014041464830154728774798511718308129400,6277772272346274280535789582181135934873365858383880563324,6277676489913423901880775988563361251857237551370967493245,6277847114749174179484818500597590707610630492458692389503,766317930897634753646663177222743523288326638690118272,766338759124769388740465469616260323631448264078011009,628634167622506078871802375156131823712710908490933268146312981125,33797732151842458151560,6277775265501627534225630920714493142414216300018147797645,766317930897634753646663117765340580355087589159742095,766317930897634753646663117765345303334081998359898768,766317930897634753646663117765340875611101149802015377,766317930897634753646663117765345598554044771750652562,470665730119670298824925333630623497362011985438359913008443370131,766317930897634753646663117680713411564619531073071764,766317930897634753646663117729071920088730599120480918,470665730119670298824925333630620901164049399827035507843047828119,766317930897634753646663117765345303262024404321970840,766317930897634753646663117680712968770671184267815577,628634167622506078871802375156131904891857252819661306146076240539,76737569289856699081030563373551248000921655949644383435106973,5149771101163569798117805057279032564874183775803977959575154521811614,3451189148037917379831198992649760220955543509930244874530479746067103,2238261106162021377611066326524069436821446501234347787689623884576288504424213154,628634167622506078871802375156131904891868132119110263663693671076,4071373234477544206331124453798235369602665624255088730005097023056549,3451189148037917379831198992649760219008154842262777713744822808652454,93544669299027679888508681358689841252316159945383,30039851290380571520295888711622188271472870669119184872639792352577465000,1897360149190390832956507090772698685639821932094638754602558941948658570347719337,93544669299027679888508681358689841252316159945386,6277811183365866578495083674836763384981030662859811728043,93544669299027679888508681365625853052827970317187,6277808190210513324805907193749648314616622556656969329542,6277763300553276526864265274500648078033940371652757171079,766317930897634753647555662666413094986585114982525842,28272734626135515684317642811917508236655686427220114583044655464655891348,766337295972740796876037080979987771457076285895093175,93544669299027679888508681366954018626135058033595,11419027014041464830154728774798311603702082495,766339853600606125956143818571690010136596757628595141,86780932066475388303167826450683514235251582463368805852425162,231605383173952464286328276155035222869462261786328817797039917502232464993227,6277772282211588743928149095156641345273381867427640650722,4071373234477544206331124543066581618926151493289115125832073167285219,3451233577464458606430223372937057162906080653203967379520521273355263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1934748935869575984992717469557603989373961365382511984920988438481681170863465424494369069046113610442847564889119798620365596046116343521825715783601686897577182728093327929614130824149071544593972316348343097777442219816389394043753796671340598436782441523038966669019977578375118326072674317664396996395258042093155626226351918395178756554707585241243147010856732528165871556035129317679562357750419296606615868319466930458012977632273072231726440432979429851012118711877686810888102854499115659291092648332228181998464128160910463885304332138539746542614326287818775845617494923296009416459638735033832966135799140987744530489118689951888381882038982036302318506885512952296702115586143960792819651223026956829840129413388092854600924946508204028872231857306728237344961459665651744800813134645951970902585022630729610321376257247078730486130471814794454384133869580083881466804568621311141781697655428221145469371994009472538155429860611667579277826111794151923184040102987009722497376732229765908776681167949701299249599850366767306064771439864079063638186058354044654210576772643850134763660553411084981741593422340427564595483306649648557402697272210946107871640770924658304929721900342527797228017779702492199610392914456403609727654256253114314150376497692350147831738618129684687748917301468736980811605943700198465212591352665618498915559851262695573103760445763521306380513962334754270383137654370209190154907202899867604850243984900850849060688041565559776069228645988499311438155321072367716899340442379582914012482905231007646154147313837084272947775117660241610748662566862722242481687146733529471051005285140177593584517722526502714139593095531273681966564625416090855740835575803496235519010951913123687214814697677674185743135875661026706441088733842736603619852582882566619371030132560724569773006824724357309330983198797297589227568943640839887397174058383390735348741453071787116915980107627989491636792864407159467253936186931552346858726019487389567213985716732370161406028351407674019837544895780071168238407511626565095756781589355678200970418318184795809601346775593676763116995466096594242978019416342616492347521147429215754410238534825717256786654684713121402557163917832186813705575203878044088157552807004028832676743167237119130536964993800967973106405554576292059683216768565984374052051166682528114843333667113415159880023584091880857595361712416494098628855982722831720164413160100457769877289158693966778900055814163129659298354532567313337299161170327114021982662309409911263366330744424776957513040623915925288033438987613221767939564574191743675731374324089184117518567026028483237707730929288362626015614355067833976028193853344635229823022961251277072668824430975722469000180993126548797639986772804243709354971549931593781808818083153161119887408416085261261355040819195413150257076856713689697584982071874644375100810597258112124302918755492848059644364534544020954029067907509538743679218302335392045123869033687923625073460108505319508050994022184094839626427438910535892183587955846865859774386)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28272950358365802217265631478004200719748455717880609063671012322656398553,93546631786383887004940308085003625503834059844914,2727366891100444987080230167200772274670983623004652797529412839355960204993277244,26288635808078586881711925433796512904190707270265655173981213852908708460094258883903,93545204538691181045059249799034176008697677098363,93544669299027679888528502920005082379311891361210,1104567870019910333801431580983046363083368028787977705,573443560706638771371071131184796902630356630236490946362056740589425007209919690346331731744320528592383]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 12269884249575682562270799046006774774299529907514658525807439644134027087014848962110556716401987635333086157153846457366611886833089169729973572564423032737127109400797925580117805343344596568583326290414917535312346512876836086209679573780011624821756773498501530989629140185808823709126596387901742092801246323839781591296897405474352477141569574755238433418789444098920363259734141816508418437131068781940127468226433478051072887284302609393860975642651865633689305736496255696378488653726149655704013727994291588912489589940041411969208134635872901899799446002917425146046967399492180416219194496600929425135087391613302808251696399174542684930596423148748951976935084352169676979688630275400366735753888516105107877018576257930860228559850312717343387703919879787091130207720682229528909503970744610528381804076561431736037081649878413158384963543954265261460300032526613877330783631673695478307382818030948638876940504597159043313838298337613604084913847993975751621446402249015898072639250775986122859065689872204663042359382008130897347487110067689947982441584638005850796391584875116908045070391767384646895472656639975311660931204304972889553476684045608748820309336776497067498792391511076851042048842727466560480461779663291711788683395569186532040876673637664542083374289009206369148607496345186988143464864150538032997306628953893155488275092948160219737227711479871383182940607334994032005830449567729886514968972308074262717401296578263515945722550161688288878806477435666098281734962564004913624622741728441340641538921867454545597503367773874176349086206591283051401121563676633786698932666266826845819048638247465271192295799230984387171774190832346916705901001527182803345214226346208540816250082332446759025471229769572913495004336599183580158989860184732991972729035931092232815202454344894510971173951046311684181617121744720524406521128445038487118980124138038918081734624571055314763054579166840662136817173379616405930980639320547674907186283299997093684169516762365092883527950390701782633318970552273239043918479101004760960397498625864064059227270451129245183446639849733579870706690654730131032561818775309241675477131923107810125120403312755655575429340445628161569759412438661264345256641246437005032460984360468167333604654143971639328004549152783539918261293477029627994720096544094616828246121544255937975388041586552459895616815230541622284067918479123191379871457733157534966863004880182440253135328426017386266189133605572369905821550698706540009564033519216662174647524771299832866871961059894565626513435269319870856724037079302445110087539299173742726002419310576447022426527427639893042130293314461392209876141251198366322041640111702344466304516158430903704032287158262870679861502205)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1393924196049983499772976061068607975862269]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 510 s15 11776 (Replay.Compact.unpack 510 11776 2375482110441339127143653052856752990295505411299376818106017697323116126099991105917935668903984703649323149699331087160168962864433287145774883362363194742348431778120856116970827632976588742740978543103560793604269353669771891430733231873852211551687252900046859676079132652362458067076271197816434680842463057404214804413790632867110517737630514790757643447117803793092062314639271166849675932729582460531193219144359441889723848542549696234045816586336902935102089915783251622628434558017372725213098991181053023028286743450054397184859945605708872589236920601263033402921500211264875852672625162051064822994576446093978042140267299496071209108073215936981453266582588648144254398604100461828694515535814979913530554851574016758119698775523193012029893140519622333842244607726820531042102195119128584388224428075903289641312363570389798083201912684541453229772444186323170863635551320079432770378854077467478247602125756837321149462236086542320254652438014827124066635283991045320579445456717678617160818373369145996472756670976399303704370805110267921473504922520284818764336210106011757103013995857118493096173332206569870634458261304175568561182450767176446246698860978142461560379698117138725440063382459317903664950987666013531919907670690127925582627333275003795523042830632984201002477117947711046284116707876664564691185119859300345230225280893485348111601113839875819483095323091435214235952163540863555161078166092746794225661641343414583353534760334440452293022736119461847287560581071845691289832653873981342938394701086543040793296755041028534834977825621998498281270848747007415744659298574800512016081479915758716991142594758518994122559411008977236799857436849963623970179051591898814877404777690499561849426271395461678232595366969177839601344052896274601767695632100497159202144115523768006578706243351662549447049821758178723456773614550141055596055760344537367209578724913508308167326126160924150778195645111441367867062221591317720696215421737792280330095498122460192077025067629449570176319275099699754154245326427083541963101441670482917887711984180074070875087347247027676112950383663264346385973719595143822456004909514483650559315217249349979470627543230876194598495097906604279018650077927336915674861879798463384798698463099728341312593607200316620444715913434182254964545043392126710363001819883059988283325977246042515966117900325373711944385451128566423733325400022900350803188721152058970748835070388684995347230724572654316693049923049190277278037640871996737581555813208325124650500694351739083580977865734493667647716051867409855755911743765176360184273472767638049258094595251928891152885027103269284185875915907731795799556363344195822201552159233914042289642054187287209094921849864553986218470587380931669924072805035225685616369948802155784)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448825744565543067670903108553246610365070763447363305472 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12285
  rw [show get s16 12285 = 115792089237316195430448825744565543067670903108553246610365070763447363305472 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have bit8 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430448825744565543067670903108553246610365070763447363305472 : Nat).testBit i → i=40 ∨ i=44 ∨ i=57 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448825744565543067670903108553246610365070763447363305472 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448825744565543067670903108553246610365070763447363305472 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448825744565543067670903108553246610365070763447363305472 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=57 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
