import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 39033266823171)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110511187370117)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 41232558546947) (leaf 41233498071043))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 81000833945388945089052676)))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 7527046286980775231620)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 44532435656717) (leaf 6493974569610265067656))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 46730922074131) (leaf 46732801122323)) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892))) (.fork (.fork (leaf 47830433718291) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))) (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613))) (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 85232590957989897477251082))) (.fork (.fork (leaf 85232590957988797898440714) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 8043492070650799079562))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 52229017165839))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)))) (.fork (.fork (.fork (leaf 122606352326807) (leaf 122606218076311)) (.fork (leaf 122606218043535) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671490523280) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083)))) (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 125906229436579) (leaf 125905692598437))))) (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)) (.fork (leaf 8412526040113556504708) (leaf 88859811120682653817520134)))) (.fork (.fork (.fork (leaf 88859811120685952419553286) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875364007))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 128105521160359) (leaf 6789194545579406164104)))) (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 58827026571307))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 59926672416811) (leaf 33538393350181)))) (.fork (.fork (.fork (leaf 59926672416805) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 8707709976289488437388)) (.fork (leaf 61026049810447) (leaf 91277957943850287122169870))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 131403519221927) (leaf 131403384971431))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 62125695688749))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (leaf 1466419)))) (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))))) (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))) (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 101717107974313) (leaf 101717107974297))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553)))) (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 68723570810925) (leaf 1564735)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 57729796874311) (leaf 44535120453641)))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 119311039013063) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 7181279307) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 51132458688581))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 1712209))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 63228026200147)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 121510330785989)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287348761))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369)))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245001371))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)) (.fork (leaf 105181121517887267174711324) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 8302034753247350751392) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 125909316706469))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))) (.fork (.fork (leaf 61030211084363) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 138004616011979))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107217) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571701) (leaf 64329148440629))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 69827243532351)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))))) (.fork (.fork (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178761) (leaf 3178765))) (.fork (.fork (leaf 3391763) (leaf 3277077)) (.fork (leaf 3211543) (leaf 3277079)))) (.fork (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3277083) (leaf 3359007))) (.fork (.fork (leaf 3457315) (leaf 3326247)) (.fork (leaf 3244331) (leaf 3326251))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3408175) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))) (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3342673) (leaf 3277139))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3490135))) (.fork (.fork (leaf 3178841) (leaf 3178845)) (.fork (leaf 3342685) (leaf 3211615)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3309923))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3178857))))) (.fork (.fork (.fork (.fork (leaf 3211625) (leaf 3309929)) (.fork (leaf 3457387) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3359091))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 67)) (.fork (leaf 195) (leaf 1138823))) (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 11275395112)))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12080701492)) (.fork (leaf 15033491552) (leaf 15301927012))) (.fork (.fork (leaf 16107233392) (leaf 16644104312)) (.fork (leaf 16912539772) (leaf 17046757502))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 11275427880))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 15033171979) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 85771570872336) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 139647641436176)) (.fork (leaf 85772107743256) (leaf 92369177608216)))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 92369446043676) (leaf 95667980976156))) (.fork (.fork (leaf 98966515908636) (leaf 10469629980)) (.fork (leaf 13892812828) (leaf 116558702215196)))) (.fork (.fork (.fork (leaf 123155772080156) (leaf 125354795368476)) (.fork (leaf 131951865233436) (leaf 136349911810076))) (.fork (.fork (leaf 138548935098396) (leaf 139648446742556)) (.fork (leaf 92369580261406) (leaf 95668115193886))))) (.fork (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 139648580960286))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 13892911144) (leaf 116559507521576)))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 98967723868206) (leaf 116559910174766))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 116560312827956) (leaf 123157382692916)))) (.fork (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 15033172047)) (.fork (leaf 16107823216) (leaf 123159530176596))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [60, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 8 1 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 16 3 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 42 4 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 5 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 48 4 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 51 1 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩,⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩,⟨(m.pairC 13 0 55 0 (by decide)),(m.pairC 13 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439812,43759407109,39464570886,43759538183,43759800328,151735020720138,46182978195467,151736094461964,81369497767949,151738241945614,151742536912911,310099059052560,327691245096977,362875617185810,433244361363475,327692318838804,362876690927637,362878838411286,433247582588951,433251877556248,50583172648987,59379265671196,59379802542109,332092513292318,340888606314527,340889143185440,464034445496353,393666775060514,464035519238179,94568470122532,367281180872741,376077273894950,499222576205863,376077810765864,499223113076777,499224186818602,23356280875,27651248172,57720213550,62015180847,53959954480,62015639601,57718050866,62013018163,178140481753141,230917039886390,230919187501111,178140479787064,230921334984761,459649822396474,477242008440891,477244156055613,512430675628094,477242006474815,512426378563648,24430153793,28725121090,398961164933269543421546564,58794086469,63089053766,55033827399,63089512520,63086891081,34536232497912903700555,204530908565580,239715280654413,204529834561614,169343313154127,239718501879888,204529832726609,459650896138322,486040249208915,486039175204948,521223547293781,521227842523222,486039173369943,521223545458776,21745864794,25503961180,29798928478,408630210234900743977504863,32174977212080062009440,208931102888033,195736424386658,477245766996067,490440443531364,543217001664613,477245765029990,472846644777063,490439904563304,208932176760937,490441517404266,486042933760107,486042931925100,490440978436205,481642737930350,427975384820241810414702703,34536448719079703908464,244119770468465,525629111111794,543221297156211,512434432610420,525628574109813,543222907768950,525628572143735,543220758188152,244120844341369,525630184984698,552018464051323,521231599505532,525629647851645,525629646016638,516831405510783,552017925083264,31947657345,33021399170,31408623747,33021464708,31947067525,31946543238,31945494663,33020809352,33020285065,33019236490,26576785547,22281818252,3664450022650534889795930886285,66311590030,67385331855,65774129296,65773605009,65772556434,67385397395,66311000212,66310475925,66309427350,67384742039,67384217752,67383169177,60941766810,60940718235,56645750940,302267762492004626020765853,274910391472286,266113224183967,266113223659680,266113222611105,274909317206178,274909316681891,274909315633316,257312834621605,257308539654310,556419732115623,547622564827304,547622564303017,547622563254442,556418657849515,556418657325228,556418656276653,538822176313518,538822175264943,538817880297648,279308438048945,266113761120434,266113760596147,279307900129460,560817778692277,547623101763766,547623101239479,547623100190904,560817241297081,560817240772794,560817239724219,543220758712508,543216463745213,279309511921854,274910928015551,274910927491264,274910926442689,279308974526658,279308974002371,560818852565188,556420268658885,556420268134598,556420267086023,560818315169992,560818314645705,560818313597130,552017925607627,552013630640332,4107749085576597710,3723878398533908715133967536336,290175846595386507745562834,35421892403824187412693,295012731564574974149791959,309522645737434884140306648,295005647204103767823323355,25962752021863695240977312612389084,311907879299243541086212318,23909610725211147210975,2416152801,6174249186,10469216483,36780085477,38390698215,40538181865,44833149163,7248122095,11543089393,37853958387,38390829301,41612054775,45907022073,116561923903738,116561923379451,402469848453372,411265941475581,398071264547070,398071264022783,411266478346496,402469311058177,402469310533890,411265404080387,411265403556100,391704363136410020340699397,391706724319651455163306246,31289353326164871090439,33650536567599693697288,394124871286943072905269513,33945864629959086248202,200133935993099,472847183614220,481643276636429,468448598135054,235322603573519,222127925072144,508035851194641,516831944216850,503637265715475,516831405248789,2525699939344351588937154498838,25962752079892577304348280902127896,101210296602,37635807919851809476892,257527913381994995692802334,2079965361398734984301899256096,111947714849,110876397860,3050432971794649084212494340389,139587144321126226558567657786004550357399794487590,114094936359,4209126706414113260082641113384,29856974723800339790458176694391081,461828554846805744978694443,461828554846755158853521709,473913975381508598435877166,2476177510334555939557612818735,494455678061052546466844977,2297839181240535331792960917810,295012731600610359648588084,2060145022143449308805405741365,2476152119350389026210031046967,2139382855178826834701491671352,113021456697,82956423482,102822875451,116243075388,301056917940763964056211774,2060145021258005580073207730495,291385511383846930658562371,20771653705709708026163038458679622,461828554846805749273661768,85080409585223917500413821525277937993,278084965896596592349352267,31288614639056880046413,291386101679666085457367375,3060342529211794655077981491536,102823137618,2416750342639168027681126224212,102286266709,113023684950,297423793991242605182685528,309521760167592166357209433,308311653576219430940381531,28042366043830084112733,229723062631056051436032350,102284431713,3773395991840173693419877044578,696981374102783336584288512231770890441059,110337495396,478750269027835068952154469,484784271504135513069195623,295004909280271238586569067,301050571450086497807700332,308304126367774272855937389,2525627403204806843238224007534,2198811231504886504404969623919,113022505328,27747218134252147839346,2535609513438380717716632736115,37783417958417406103925,309521760131528172886528374,3783299521305122794240196153719,470287788290532664729211262,105505984895,8600633083084023788327799076557185,470277161668759962972721538,67797605706495997883648211980384342406,309522645683378482124132743,301055294375075096216506762,2535602259293131225968621687179,102283776396,309522645683402684265075090,1881890119114936044387171766675,83086648552810605844948581005076337045,27009186215327559356822,302266581756288517379789207,105505788312,3723877189608053071708579172762,309521760077484981921517980,170161387157184808187556202357419348386,70456386216624327301416111297609929123,461828407236833154376339878,309522645521242297663721901,10304702164991478401066422056653230,111948763567,301056475002715806500065714,309522645683343297752043955,309522645611327497235796405,309522645665370692764242358,10304702166201142054406405964435898,37192671763905632932285,111950074302,4129922732009881355041239863743,3793203041324257920268678074816,102284038593,2535592586410618522293267632578,309522645737421677652578755,2535602259293131203978389131716,284130628156466261864092101,37634727005355653272006,301050276302176920407773639,295012731672674566863458760,3723878399419406515654096589257,2357267556681259363553881133514,1881880445346907620353327534539,2218609807291405805607284117965,2218609806404935159401411449294,302259054529800367040696785,2535609513438380752900200042965,34536232493505190302167,297430878405763610013012440,3050428136091370625695795515865,3773381483992360453135567819226,309522645665335495506235870,2535609513438380695726400180703,2535609513438380695724521132512,24339961177118580650671964993720801,2436495720376259463441191571938,2466273982050450724810612576739,36749283289814641971686,302259202175839138057359848,309522645611292299977789930,308303240906033336071000555,37634654943360616010221,1733320387077744297390018793966,2535609513438380711117683921391,309522645683349892941976048,309521760131528172617110002,295011697718145550341771763,696981374102783336584288512231770889916917,3763492480381408740881655828984,302266581756288516842918393,37192960000856571286012,307104350853677382780359166,304682365432403356507214335]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 440622484011376377071990887509965281865277346528444857054379391831053258222321248271280840166774977463352347344989226309674538956621063113350055835328842237307960459580288430981449730498652187681765165717142816595803995061227040046577514530098725047872070529823160928047270989281375501521128732223291508207120058866786377158406049923156715296708086021547808888599512535717331073580389808409627427866903554399043378477694817418774447112691673252783179952663264387246758057612015152249872715371758927018218342895807075987688882332398860247605895295545161410351850417822796036816635165384031419331064624436642874469417171788375994123181080277114502004942331821222888316557024549819500800531662166925518317536010745826632519561278587072109622817534560821193360615195714852298244281112483695149895379734341296055381294369380754244214038292750133236465026032308608528236233524122862282254209385086453774574148117284893178456215371536772167913102840612160918386280125595282739851598955698205535869522119684474009238583420161338165416442735501526834452874036763218141451148837748797700310936353682255968047135129736659906041922614377136108740245499342292808245612416101437263310264516652891226739895924871955973832322650055248739690906908443446034023274046353923047408284580858291828925805845732807295386317166266369044080615403107970253590290344368240906580692789583021124984369258243157214274837119876154860036456771171754300460715097913897271418608509583381018677511743230122033530497452879068941084502904093016060402106412917391181724021877024646283046284389276683186755360406214564007699279060826291473594934046819670116198669861482994581906198141384119368163707140384232179916201110787269012004086146171586457361239972442967065170239654223539450923403515734467085418464859491619116928533670378809294238189425127702405031696059636125940346552749125295113173482140962264808134219736610574134490406914504131048301448027104358347641280232809977357472941796866236476487734060949321486275090558690075737582360659335314695203476190868801815421033299537002699117687571658628787295127278733860007918601073867813242213681760940072307810440544415896350728478865819802342294456559326463242152548516479751456471780198766228112430922901362084702559964770166160837230297856922352376418702367454217599463768876007618466803159262633139850464973372703352862791167169106267296793576759320828237854588473725108218629437286503536007216779167306545391468003385937776844036750933152857637360048331147459347005761820889872200781460926579321140371278057718212078708744959903504110494080374894565047710688692754020522382738171291221264088845978366512987152345752172416571250985873674056458013771627310525332112509731223589905651497308440691291533261026464178766934643879614089588078208322283651946530356153646174986069496712315606892421443203811102618898481710592924349946345783624610802291353232792699648114810461128120307735674076026995248195554860179879559183306468307851332404795565838365997384351707257367675753246865421165574188226030893342874551289517964084098852438475423319454933920494555174282679351120197588643157287017681055439048364460071943006237273091926659338525182514570874594358157686059702661813833077464780640575075442778228599405152660060851933023391666624393787488420358722379755950206382612018144860260307326451439775606622374012561584893599078996550104370445754021759152213021007160642220522870695291042405578726545641811883933315699375145209700103675480574231118442272099695426205251442767325524305032001332133639669388627827806915025687526332783925508306497249101300016711317344556308980422888295121274051607622067698888151224263727456704531405691725967059704163602733324384445741578401282670807710832330113030648028010643037103686748666945342640953785428160392396591236744996326837325608698586084985968390325714499173862703109971748715285731491498638794177836357958346676435954220155622835528631244768457828633372065810564289041656498545679244172636329830380782993641737694462120973938862913284210283990889442340690816154007319939446963018259059840285667123597402417916011624838063553324425482067369282300720268784325351501017662143864140764339223568867249982071717061946691402197096826400683712799414679588634580487711119019724969162803633474786885459179717144839101796814011230733231521120463838260915266330054315353545370207157852965776041528808145026108243304592888191206294530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37488324078818037895681,37193104116044647141894,5397422868257550026249611619783533401472406029,29856974740725743986936139547644430,696982703330798953933988280747377105998355,30830530399284500837764638853992980,4120019211105230444888229417493,301058836456188620449813015,24989077542822864908519858592584216,3773395991840173693417729036825,70456386216624323759461067773664432669,309521760131547963826410014,372358007887384040822149664,115170382370,297423351269384840449135141,461828554846790351815905831,3783298311641415349487571767848,30992789678531565930457468298039850,479948568225676996370371118,30506011848043778176238361639555634,297423793991242607867564596,101210690101,479958604479581744309408311,70457359891139638563532955323616924218,696975387951878086046353748768250269405755,3773381483992360453135567295039,696982703574227489305465605738508566008385,302259497341767518455140933,3783299521304960605267365433927,114097164873,37635771961429442105931,4129908222390964493305439720013,1257898213499594034883698889296,227305210955793596409877074,3723877189608053071699988222547,276871759909884336914338389,3723878398533908688737902826071,3763492480676610742045980365401,2436495720376259463445486867034,3773381488715303467134850044509,3060318349957280364977865232993,25962752021863695313052498836361826,301050571432061101766021731,102821302884,696982703330828645146361929322973008728680,25962752096817538850997489246409324,111947453037,309521760167611944681116273,3763492480381408776077034001010,36749337333016075899509,257527470516024240295744118,2476177510334501825987165655671,305885979562621034839183993,113020539514,110873252475,302259497341767517918794364,571742174032912832430850755511723606807165,109799772798,461828554846790343225610880,2416716485041508486718147039873,305886274800611405442912898,372366714822651027402134147,372367305118461386107785860,3733781910583041515824864039557,2466199027616526871086307971719,116241765000,295005647150034184015811209,36749283289818937463437,25962752021863695313052503131984526,67797605706496000835523644320311874195,163514598081719703039442565708676731542,34831632655246777520792,3050424501049698372594478256794,111949288091,2466271563903663596975080739484,285340734711801393967174302,83086648750900355681845256572353122978,489630011036498777707057830,3723878399124258614864468775593,32470161148251430589099,696973397761173752458366480077895551161008,454574999821002989960434355,29856974723800339718409370964759220,37192743583977506771640,3783299521304906568672933286585,85080896283817780883480220993607144122,114096771772,19959772940113096557003625862894271,302267467254038449236808385,188614860271684261275112130,33649779844097590301380,36601258895891119215302,23909718829193849737928,166172485690399667443894345174160052939,272041074722333990310548177,3773371812585659403318149386962,23909772878986988360403,32321614270791040504533,3763492480381300700669818606294,256314707179050564649095895,696970071039894946381681397786508253991640,270822406301289403860783833,15416493386690639906371913330037469,297431911243254763545629406,25962752079892577412450068075025119,2436488466673677744489534001888,304672329250560597161808609,37191554706249824998115,3763492480676610709047746138852,32026394321216353145574,37486702611429177889512,470287197922664710911759082,459410703171527897864082156,20365421132186129965482570888614637,33060384698677232177903,2466254643221347166923028042480,2515764992124405309390612992754,2515784337298990773598057009907,2515784337298990650452754698996,2515783127635229215281160000245,2377133843235266624492458087158,308312538371242875119604471,278084522940441686430323448,2218658173032152608243228480249,2387030109256473946003744887546,2466258271770738283597288837883,2515764992124405432535915303676,170161387157173928150219427905388024573,2278072040624018564600384328446,2387030107042054009225672004353,2466254643222373994235138282243,3763492480381408751883483222789,30108185147923100734215,32173968282603196322568,33945143970446965805833,34535439789602838221578,31583672463447323906827,309522645737445879256584973,36750039967126250623758,36750112020318482076431,31436639013189729227536,406215605132538870822867729,340930363831959589909009170,360275538129070279925764883,442483380261475680100225812,336094070185619924984599317,336094070185633119124132630,319167042423459685991584535,355439244482743809678218008,423138205676134613663027993,272040779628476411782599450,253902021312832249476518683,406213243949297436000260892,308303240906033340366492445,279289906697023172663087902,297423793973223807016080160,1257898213499540007081870234401,1257898213499503969488221246242,3763491271455336935668464653091,3723878398533908715125376586532,3763492480381408787059264885541,3783298311641415378067088446246,8600633083084024328786146398638887,696981374102595161235098419262847787504424,493256788495342665231176489,493257378863210619048629034,483583611051007752809288491,488421675800973269150012204,4090301396164705704361229620014,4209114615680069486109910995760,4209143638755366494641562391346,4248752881947676631531862561588,4129867110352403048884752454454,113023030071,475112864947218479671546681,475123491568991181428036411,484794898125908214825685821,489619974782594029768020799,109799904064,282920816586768161509872449,282920816586768159362388802,282920816586768155604292419,282920816586783554941096772,282920816586768157751776069,282920816586768158288646982,282920816586801147127141191,282920816586768156141163336,2317687329478804772491765748555,34536232493501968683852,30255578934535570723661,34682797512225863111502,25680714368654209061713,23319495072034088424276,25680678313468911031127,37783417951811477476185,20284796639806441709928708836299613,1198451700629332496592531133281,2505892906980683546669371757410,4169536812676645655879899419491,2416677798529620899475105157989,35420883269812655395687,1723408403692193909041206793067,24795342688717003559793,291385954105665107338072946,35569448322215824233332,3819512132756706168,2416739461273719756116578145149,2476144861072528324441068770175,34240472021809630516097,2317670402008627025684533744514,20447046011897116604632826269275012,308312981777792936201655173,25680461966938727682951,85080734133505068915752721102109676426,249913038346299138246847887147439756173,167502525477800362327216208234809529232,155537688445777277235920120474265064338,1377629194593401295419422526826369738511256,27156778182317086839706,2436525944407211570107343934363,264782796933714012697236381,308303831273901288814613406,34978161647371867460511,2416739461273719729718365950880,11151717557364347468128461730841824816100414370,2436488466673677744489534296995,2466254644403037672546587513765,166173297343346817027320409715485774759,160190797717480926928280161294508757931,696981374102783355927101626065837685740460,3763492480381300689674970960813,277154422952952319775224271699651990448,250569863037254002317148130494045098929,304675872664733013758579635,309522645611320888086336436,277153449228916991009379161167478526903,31583672470044662272952,2387020430027524740010880537529,304682365432396758633714618,24989077562165678022353925388538811,279289906678997778231399357,17363723546047939931266652725711806,299846662153940440689710015,2218658173474874466012257719232,14604939473534092629258219501261763,1812561850579875405708351378374,36601637270827585770440,3921925832277013384419533460426,32173968282603196486603,34535493832798366831564,36306615475246240863182,275659880251032605258060751,286549955535098258517791697,37783490024808610927571,309522350535433726526886868,37783526057994817868757,26043881727984345999176293940335579,317309547632615659758158690172641915485339541842367456,2832520458062155433599218324450,696981374021624002115110838920198847861741,26043881727981984815934859117728755,4040787420632753455921579234293,1125473186273193690495435806302118689965776031868654585,2416730997464618722024078578682,37272573979635395921897175326589753788298772550655]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2845710605001029407562942137627018384040328458828931555040199748964731021825073931956739047949341910807496717561057434314319801245360533145441612228598692323153421161834221353811164659693738818346987844612415966470959623949055029528425493967262731804319746943845316742802345201770583124192768697509802071627149890909814392186052797008716367801503301555812539058209519406485363262329068228882952867966848784486734993157440813978347535040868864390814130154466856920806466788014916897112772863073690234194792757906825575067498464214519184844879579142736602017583825395821821520445754343935463052668311224176932836933767832005881300966672747639702984626240370742816168132815941690352046505158872611392899220312137823843694611176285475103364432085764138693260651153921522429231162565719949519180196435328739967295410475892978227106625051308587441380958555578421407483846463837004171399070331108520193429269805574125632346163435636777037364603117170952514573055443071990626257305194298354342107891080209381050682001767945132054216885905290655493666838364052432041786479448514837503528847688430834217237356778491285146206338164333690705572780648597279736047305521282144327815821767118625761298890503491678817677047171551919428378363845620783962284226021975025930617436373481833217777562180007314497650025411297737510710244618718149924663840985404914954500387761280195119252335727274916761586234615998191447551781498565623491678261630701567455766425287998245091363097553602824559652688300091144877763013347354445651350183384569224812374643066684990164734924598575511112327117708002090379629053932929194060568557520199347465232869046570285842347682798864163311623681586676687069271940434547087157901205036993683262214235543712428534835305491205028902178853295325356740561539344482973708086976290718404100429124124210763995944157846593804117822251017361679437535785359298564964213432886491481721754697208913138945758169811070009028976954613557922300728074595529209072797975570523410309900443296835208727268563065045697836536452990694858686695077153089933846016492994492010397174425216222447554898971741376257384669379758434043050921533718335156456082917181672835507113684798617490845059786062744067313961146326228800579553942886523187412394450356007709945200443379598752815030366823067781437580793891479748272098322073714736536682779446331277033918908003265991619641544841975694499274521730101984442226485042617976167231696838223893560371366014105374022012603031040765099846228959865498140736233065788339313030434419150562607975441982687458105003101081607148915499725661062439719170747076248914411050427650049813639795986327419627105247266583058972848643740329089345720773613521224625170717221235397584883704177799416250284159215779933199460939737447469043290444630764090597167657536857725980440854970904589502056029235382612980848012149343449964263996212400954583360083834823465920968182392212155917718906952200230519311444873385450266359453261420988347197456033637970867509301440000314242291742265831274926254383105216307596425694315618892564722574142208427724779001270038176975191289863428232192431937181524176370245212457255121160733582399258723835144959108949176686353388052027359301338262101804347243306733203639970374722872525873470410295997043571541727457145886908743626410943186757109016107793498874142291704620038483234254350092225101582077674130076228824578841623942116414575072363612174404595471424290885632031559823471538493109599972720084617906630089495223109165687821104662935118974608986596963907463309353115490115419720651245700482596429032905690914721477305854459675031591222362676421360320151247525119759855040471081260513637543889312013087062771322411230241834993408389586777915225833187583885061466139647496359899133103758125372991060463267552618171932493384238416948402114376489171642936231635481236628642379891357947363389410617314122135249341861651173247867463954448351262159764826696524141956168976760418025316817254456879715170215748922709535392730843276)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [380168002392596665094567311982422365111180523290694657,2307797108824511213115429229571,2436553755900015493231129433092,295011108088942715088802822,2218658173031143797527308801034,1393956766192847460915329800310937283859467,154205295978110067628972771087208682509,158193547863025361476930837198251365392,17039685887048791119097532441885587752400950291,37045314008291889779733,295012731672674566862410775,32911838036754411623449,295010370201160965587342362,1328615238961551985236105982890215088198683,85080409585200949090504828480282989604,1388516896887678726222996641882120607732776,1312271051200812572689651131611051885204521,1350403942564537833399225782042702287705142,15172846946064592977805315045987399,194660524026999681231361096,298634195532309352269354060,2436495720228595419067758449743,277154422952952319775224271699652514900,1339506269842891821955375832548627236918361,18661936393038280880805719147680863,297428959638095568348845152,696982703574217583366856150860193460917345,2357267556533577324573147829346,25962752021863400093072131648689251,309522645611320887280112740,302259202175839141010314343,20447154954256206821151155791467626,25962752060549764262578405214033004,10527198652596599713235415390472201395166385263,28042438110221288936561,680641837260320210849177688211651086849140,4120019202840044132796371833973,1361289658887129437629985866436475190383737,290166990302589734903616634,10142403264407387126731452154549371,295009779833293012843762814,33208084954392925541504,85080734133492979066594167933251490953,2416720116099134423836301366410,285340734711810198651147403,85080734113695610434880810926969328782,259947093583189105867265168,2476177510334664067738701993105,2436561009897618968197820126354,276876482852898333780481171,461828554846816746537981077,29856974740725743986936139279144086,304684728399065841694839960,35421784130496021435546,301058541308287839143498908,309522350427382521721099421,229723062631075845329589407,34093618750726335108260,305895130084535885419648166,1782829525577892162237975368871,170161711735163218228594813644361831594,170161387157184803759436836566828192941,4143813095423579310,273244834714925284021343407,3763492480676610735434146157744,3050356800613450082206221505713,3050424501049698372593137063091,168167626213903181131345639724951934134,4050661917871631396599383659704,3050424501049698372587767829689,18243686561005654557808087485114705637470835902,1065681701128784267321395332142932783121537472054203589,388084079850297963568534726,696981372966780223431342817348940668376266,3423140386208715981,309521759915285021760066767,85080571794990405781694210867874370772,2278081712620871291992487630037,2466267943767591010989392139479,455773889440793453876876504,2535609513438380730910772794585,658865096222845462188230499495441822291162,35273309543754053522651,274454203490631046900323549,3763492480676610709049088316638,3723877189608053051911195858144,2227012519653604516969650643044061765899489,30506011840789780536712617361970403,2456300343153096226788343452904,299849025120701881922098409,295009779797257610433041643,270822407868612443466765548,11017880379184799049899801206492120752510080239,160191122354921565875793736401976956148,19797493857452180447155474391045368,85080896432393560500852723380489983225,3763491271455481086042254513404,3050435381382074904257051628797,36749337333015270102270,309522350535497504375313663,2515764992124333247398260118784,170161711735163211439886749744585643267,25962752060549764298615998326019333,305895129976429699126924550,164838876416803102332665157564029080840,1604558906218305766707298178314,308303093296051953671116043,23909790886787887797516,309522350373323924439930127,44214974365898902536844484252674918008472383722769,2387032521352242679496432882963,20528215254729396253992505972135189,2535609513438380717724418381078,297423351251352848142472471,64481527938966921497869624522338571712732813491945415402263850,2505873560773170629250093290795,309521760131583148199023918,17039446328262478808116511819330506884757198127,2476167837747515529981718926640,3050406367162404153156858975537,3050387024349290319090063021364,20771713134087214659384079620969784,203121970107112593835693369,37635789863667294770493,34536394557122156008766,309521760131563356989199680,36306507388855183971650,1393962083753946968700809828718142380971333,297428369414349415783273799,166173459731331928607828339608989144394,2436557382677474330519436203339,28558890586300848794977315641627980,297423794045288006176937293,2228552017806835285576793920847,20203657036208627144682502389765457,2535607094700991528149591102802,2228552017807249618943145874771,272040631477986096472167767,25680714304861597832537,2466258269556318346819215955291,2436525943521749829172438275420,165508034337998357992674528516778104160,302267762492004611255801185,305893063778893483495560547,2228552016921805903403476587877,256318840042486368486102374,170161387176995477069626962895728022890,1252388661319736990660199938213512211207532,36158428903343928513902,295005647204103770776638831,17687865733289146659803410784458097,74445774203715786664649797383481398643,257528356446190115056555380,291385954159734693022897525,3723878398533872664338930374007,2505882025615091047742397355385,2436545286334863663240038782330,696978715159736605054662801764389818602879,281709381649664939238495617,307104349142302925967627650,2525695103493445145635467236739,33832128924828120125821589575046532,270822407382285270320551301,270830672082147016885278086,2069065681615862216261681204171474283140488,81849667454010906777416687803055242044370350970252,1355847134777367443422545410804162556204429,19797899940475415060339222150616473,2377133843234203759587235861915,2060175245436675758910058468764,36601078573765005841828,243021246520722781740602790,34481304688683962324103680413308327,1034583358044311657611519524814524665927080,2476177510334736138526879454633,299836627539363550102164907,24339961177119318538453712347698604,11240925980015937107513097476917459574980482487,42588443947335082594353693377302861268592801734675879290508746,124241020251881724878482384709882280823702773994964,26287240907278158120146515670472149,7872221327542106310197376964473056964096033762570475216020893431620295714427521186112760452271059989592086015]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 98177014808938387086476328923535617220558932419374417183892775847322671538566299575113048585920790381363150971230252147563563658957549702413478667788557440456610270531150752763906777975073679478622421094865575417181375020218769269228541975674583248215735262495728809975326746385138567956722125061628902571105928305790531758168181356676560128221062442701226658502672083805035447227969772953944104711821127315517256972759541227834595500321252843705243531015965132732631317297830996279765004678182503688359778210237186017397650229290600162798504752489005050880141205517551120597030556094247950287917751522939420703855587746899645919536939874891373884792971880650479693867106996953555228145939868659541498625987433463520096756028774620432970002099472966573167166826380756253354945781562956946433645480210820993954803317512701320939279247010034522542418690606623223580395107717163845060389300764884740299353011903850216768240874747167326382942485286616545529688192265194145637556850627058045184158652992825261103488103146414722601796064103404676150897554499655303769668432544352927303241274861961258657078284240211577296438826250683679652202347235287034667136886202497370571464683115519397309318303863184562370396542947722643850813717764294007001660282804112548227817419171072694322448199400351650456598086212174657906780392475708850281939563287185358674317645406537913464584754043345538515751122083278537837834332058763911577766808386528122678363325687323165972791435521685547782572633135965411949489024358570012603670319956034622303042366008258151401129860073233825720161000892036796108167525940439052224600767264391071598153205737140842886241682873742165583812481436901520236865188622933087903566146916559957436914917552885705780846959597122085651362741600154922553198752212490234879520849758796168210692813157884985360980448324606746171810817461013405716043029731636893255002938252384470228403546965476289201584577241541191613379013454603325125781505535213030459608999066751026340740721148655664573916667185432689014426434587019074442024189434940848103546044813607866600749325195859375622085763542350407702277759936121742613672190004212333255243158427055900808042672879569816675282871012477181849870929227910853102309475559967020946997662004896331348354265712051285281540854034269408696093115633015285247753315034195059643851243931463728343055774646640725014804132413929805430677998702163968928555402370940737417836377732386609833607245163872915536789625753214860897144893929307387426452108809897743437331269440574093734351163136284525515932015154930399729672276247789263690952251845192137356238624874370072039814260119737631430118107787693485154753943949208597298083734724192248863034987744754356417522427848233642738969307888732044636954290501919199932869764061199385761563874545098029222221123964442745121630541219473792444574371283753041276734173144852018382374816565387052098156343431412641361805060809956700076725405294437163273454204561022967050074268634271199896833406050492644274602465641365057585878095939259160490430873377804761242500390427287787013461700699603871767279260639465107863825615861315079262840449402881575095307899199140184000802183743157309170307360416128456603575153136647198501154024272211947041341080111572562620978862819359561310965200902726902968053870006441269172055659361566939189292693414490484483521680990709352354867983754200129987593707697749549910171223779136643664765886607585521447211695942393401206497837617404743978783507151875236611234944907953595176596287032988081662323902730298970300874168907889915852978511677187093958136)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533818590357076350550,754365772826956246500077145788839624902598224763557466,33797822254624552359516,276871759909884328860096093,273244834714931881091110494,37634654943364911502943,27585225980556892053241351174395488,32616690140372225660514,37192960029470452225636,35422018535405181605478,3050406367162404153155515979368,290177469963009358474122859,309522350157142350796527212,33945143977044304172667,170161873984468820345710939664747959954,304682365846738904432776870,304682366351142062699189928,37634745028553745438379,170161873895337137517181594061725636303,4017553956854798082,170161873380352871657843452785860679436,37488324131594596030224,221259843537527143557633810,4594082886394812179,3927605124642084628,281713661888771788001646358,35421856179289668884247,37783417958408547637016,37340443892473248225049,2387032527107626828289685722908,1604558904890050121407663052573,37634745028553745962782,19960278086147424687326398017050399,295004614078322860752017184,264782501767774642820323105,297430878387744801109088034,459410555597586292834473763,170161711576639186418065877505726617383,291385954105702490733385514,2535609513881102575493447620395,309522645611327484350404397,459410555597559907776632622,308312390563164690628417327,259946208121428378947196722,279289021235282238562309939,291384329711228145885452086,454574999820965605759784759,411053227052551430178740026,1881896165367509754192568358715,2436495720228649453464509323068,2486073775323033812326495164221,1238086335987229865071686883134,170161387157184804202645089697783486271,2535609513437822187798076266304,3723869935610413561351290263361,162181069680248262223097648416061003586,132938216022349793812399602693749741381,3783298311641415384663353431878,2268167311384726566704895465287,165508034338067274143234313648702625608,10304553583165017636569135665092425,10142403270453049909069244167624522,33832327020622881016240913838643019,10385792185693475230774514389129036,10385831800987052239343518724790093,20284846158609854566378692655388494,1312253104594410628840993462077486409848657,80427868161551126159978609706995717970,84415876746671973370733302711711668051,83086161774936595842370646887915394900,84416120135610193864954839932163856213,169496691514600756586147933799960254294,83085512698250258351621328679371315031,85080409288071160260177547784528467800,2080039781052617337283866620197561972004697,3179183572322485750752964515712,691534197289090749127813928426111381804930,37045548195469024040836,305886274800611405442389894,211586961295173613380835207,6866412216730419910959883594036433905282833476157209450379,276871612173769171545462668,276871612173775768615229325,19797493857452180447151076344534932,696982703573979861394791368157268372232091,9317956058758073430759218042018397655946250032988809205666,11107099728096437515142092564748812680227067814,152215024054979782591456440705501501353,2505877188731220968510434711467,20527680415060857978784410135041964,1393964742534457030535913208827894083491758,2535607095586705494857716996015,15172975706336231232647801678469052,766329988375351161567323510556470025410937501898250231,308312981777799533271422968,1881890118967272017599482238969,307103760846097398615807995,37488107697126567352317,37488323869906533652479]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 581955467063363728144456641883397790691801765303947560556105371732598728485816348012867490749077536814754716994231069950057218344263377641626150647551824286904112000321328674297890491915518123769544669884656206350547548980066939234223387761365196980905155052704572178614145648934236553533315316369023294956888318716284951371033033120180193173307404475849723735976143374154428820994630513307633448764404927480381389202305230328966512931325753571665724803742822733047919367500176543714603734151280977948366058286231259253871997695559816716549404729347807155259763733838363332037187756132482356340043862108189038689815399624269174495574093285570990194561906652693531382659492732546271642070788268552456558085318596542338822346703083589794260985594431221878389379293995588654197361945267947070458106633872069888862817019124591966700176157962419289919084126517967979420985013055382960133564281062371718747935271816658574589289091255225349698690360335877597595603626885831011142941114764487701768942637487864197164366595673428776861604001450890868503319933716050641824169210811904524029724739022545642820121400820580458530404002634862965886354875420153181427583973353994487784330259422923072134512540789320890816245748633927275118611319065241246348671480904450921560943869299036252180738054556297466517161580646619251849487169621767862728184306576934277228562430055018464566561366739612812429184717868423758781279740144328898759748974892550582191520598900928099980723718523679837359554485159959557233490717644474956581803830298483477627102483051245130772886680064086108608188865132028858006474152451078448683805874696518599496049909788078677672761473080542992604898970280190405187037415290085598714242475238554266185950312408010870282573638367885440344606527717695620351389463369086259155183512693647517737129829471872422821421774731670925438307950259666641121827352114084193630732375632226224848114290215904008913095785148188328472547061269612834446756773093539830813547898701752470944748492399043036737910040699373947015170728560765072986697370401494459394761815072380452481856791768498627177799880925214059597562236221206858891262847512555559974094057941733468532903715857281349950192212458579707588268830799973087408500634051184772750886519256434161854359756911727107436940720129391059877261533295698183959523839714950530173698235400514812913182555006110060150680586136841311951089659137710220191244897671407302072296070856060563378541075826887893061691742948782608877499542241854201891264746869785121730921888766470886198406574943575478015506456627689275792563474337107133260059670182190338761078902395503624354442083339565398236752900211845040813124266791144135974528457810367703456325316648171238955554922912448149757439548711417057954088291067301905091154179501782669473300488313975875666163572944712765697135455441356153613594220214788670046224549155282568052052951468417901489824485498671458381566809328749650879591270477247135120269395182592804614968493285108138655161387735845153452719599414035963219569216372897334326387346429398649209330602496580226467922372593272247780304092678376020677120759380844016724730977573291803114279310854468465745532233994271685761897055090779449083585725877194660)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37488324114002409986050,309521759915375181981063171,37488252056408372058116,272040189134397693611644934,2139382856949714265776266057737,2228535090779487476296339363850,280504588657422124186736651,10304702164991035156725125017769996,93546141148210782909695446269263880355579702286349,170161711725256063757578830718813739022,309521759915322405422929935,2476177510334213595615309436944,307102431437614166920009749,1377615235752155921332824572022193742813210,308311653576219420471171101,309522645611314299606603806,3783299521305050719057461844000,37783489987422799665187,36601583168240442185766,285340734711847580704872488,309522645611292308568741929,309522350535486500937537579,3763492480381246611295070230572,3763488851832612105955277445165,309522645737445878182713393,295005647258153567937763379,37634727007558166059060,25962752096817538851017276697385013,299840169602456078488180791,23319278795876943829049,37486918810581583501374,163512407106055497606972960848680130623,2416750342639168027689717209153,291385954105731089848113219,170161387176995471165695958634994735174,309521760077484977357625415,2535609513438380717723344640072,5709682301697571530745411503067556399972751436,225993748123297664182642430146966755411,2535609513438434796092506740821,2436547711122496689609221281884,2981114375553048459934852585565,3842681952546502449131768649823,309521760077504764539869281,309522350535444721643165794,1312253104513261183385758214297299018717283,276871169560024183193868388,28558900526089675518206931089725546,305892768649057669907093611,10973219025011673613057445697631738572217096301,461828554846766162560096377,1747775317402283200554601264791981019764862,253902021709162212166834303,299838398426794626219513985,275668145617477685215926403,301050571432061099081242756,3723878398533872686337485445254,34683914569881133914247,1812555803146926324958976579720,295010370147117773816502410,9219960152857744753955485298904333518863144319699136944267,191033303629931729860302989,2218579583702166693220635777166,849412585440368900802466848523251121002640,3892272080959114297225393608849,3852657999701982128428621633682,3971500243473378634818937559187,4011114324730510803615709534356,4040824896299801541337764731029,3921982652528405034947448805526,3852658010328423739553097848983,3892272091585555908349869824152,4050728405987642972412481509529,3931886162216246466022165584026,32128881893141095034789059252590747,466978642334430076553166445488342163859895249619064989,18243686587591431418082624043614464056018278559,849415244220879029128342661379044401092768,849415245194553544443146553105021904558246,28558900526089675608294316799989928,6958524029490594052434101684971610074817697964,308303093241988962637879470,1388477019642038119039463061381837851859119,308312980876996044913449141,28558900526089675608296524681812151,6958491356401762521767549457091928376370993336,297423351251339651318585532,191033302783254999914649789,2466273990020326920764349257918,6958524037466935622428325161483905483703261375,19960198792695831695346800077248704,2466271563903627561578576091329,2416724952245188803124070226114,4040782583748739252703300098246,960859872355620429687499570189545714437863343667747022,2535592586410618531096072558799,309522645683327902709422294,162184315222353895374032518914072778968,309522645737393088470423769,31879288760580645820637,84568940071167465324315983302302028277805724303648663812577502,37192960000856573122784,31436620943808122165474,103686598897603809198485245472714922212,33102437573462435370328911288080613,212792345033652725940263142,37635645818847963879660,25962752060549764262578406019602669,33059303885337755949296,3763492480381408787072150280433,696981374021653717518250292483452143016180,304685908125993219816986875,304685907621590061551491325,304675872592813963555412223,217631442692999842339494144,36749301304219057395975,20203617472900190184652652403366154,299836627539363550102165772,307103759260823717947414798,301050276284162521898293519,2456268906358843221427883907345,217629671805568766222145815,30992789678531565876379096182626584,119643664167198542144688481600547985690,270825949499359412725258525,2069065681615862216261681366424210197322017,4107749086650341667,1634276720863646549063301470500,309521760167611957566511398,2436488466673281339729984231720,15173064852528383440886769256274228,160191122354913103394209757267808360757,3783299521305122723869572929847,696982703574217560394166525173456816281926,257528799204034895367739725,3825483055347323281070230066113280890452743019013804857682,3763492480381156550302202992979,257528356446190115055901012,302259054529800367040469338,297423793973223808626891100,297422760919513692418054494,31338430794094410944875973737767286659651998662396132132264292,466979008825040026677786605558324281185314102087391600,37783526016212301486451,2535602251027890870688748018036,164179212059802700133947445797326821750,35126762546024131369336,31731696813386354170233,27747164064665387047290,33208012896797813873020,309522645052762382226626941,20771713132869729046107291097373054,20771653705709708188312404438686079,259946208121448173377919360,259946060457416992473520513,1393964077108608153166794202442352816953730,1257880076069948437562737531267,162184477422205975480544065952685103492,170161874024146974818928713785924262277,3169280050826692272139925952902,10304672454427731124352693495110023,10142205125085246017967721440156040,10385851615280202633383372511418761,1355841817540865734381934938523191705737610,10304702158946406058651975116921227,26043881727983312981501561618962828,20203696703488673520364641367890317,85080896432375420562882314982115383695,1125538955407991090538489326598135263804447625459210640,2466261898843615266239899638162,18256159472128042125131809941232020,754365772826825577406240721491858267745705419619473814,165506167970094456809701021045717080472,10304702135972683325216325318252956,1219655088395042812398844362936744595888542,112542584565837921279764741539048063485841340832160,960859872355598649622174636442047030644326957431593380,81853548186593037870064481060550849173017295067557,221259253493999756571613606,155536227834934048204796763342107449769,307093723817714255209830827,88063681319885046007711031458710537396011471346093,4468072241212070319,2476177510334555939558418127280,33060384707480843721137,217632328136715380398168499,307103758792315214134679989,290164629966060217620404662,110348280337824833009084591246181799307020939499961,165504058530167407615634582760823462331,36602375751213432478140,6958447802918307437370203529830940570388994493,155536227834967902260212982032114784703,309522350535431527503632832,309522350427358332196886978,276871759891869938404858307,696982702600533162113296851814684260571589,1393966071762314178256938989644094079113670,1285060426521840917223159052494453521684940,164844231250270890557362369942523746767,706470171562447216413640861775101876545089741851072979,3723878398533872721526152501717,286547594045645034651261398,10214906550055186771388298875698439845550365146,1393962083347763917621442689770655042116060,276871759909884330202274269,2515784337299044693648283146718,20447016290455841378974566117939680,295005647204103772118817249,259947093583189105867463138,6228762358285271203919088866868427142680961668498397731300,166173459780896683451999504693614680549,299839283870510164278188519,276870726603950640061487593,222469359995307095705197034,309521760131525973862291948,30911660040108546434440618560199149,35130401237668093882621646827690478,760343313363881092436545800578670798606574533475178995,5983491222863531812927662706421101068744946354723503741439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1942693835336978926458202979385032124553448666284217848086476029891284563227336877395417901353854060527567641340726273653345423296834597494794378698344728016419607999781297548352574749160678030720809778088590130877776176543668953463190756509408574510192880430013903238512861567196623844102940551833624648501901456476252480253812864118817802644229133897500338420882207713326571001800158098677692424118911122892341385076236637696170070366075976007289478824131363106918351497988153965218866163243391017417842518009401752277665947511448935327458406028511993868743044544288294215462671254946405791757160385085137147825173934899026399646193955730617756792996275292462524359023011085411962501364629555778791550996779592944008329817602148128995088642343587523070704908360890517333572474053047740305497538725174315030457604255188520910609013937742402647097086157141215880706057852008501103827708993310350939479182948921590168655282067873718412488073937400257912890479912586848154942819829571081291739575451233060470067754037036766993434886715574708456001366490921487677505779517632952894606868463879974089979788938699853538814150174330727884517157061909316899334062654175960381945103923108502034328772322948842126820912451783858939476361368418100961023571509552132742400614678685589887839327292907309174455252729770765939683720157479226084985979075766252248548769822998115782299501490478456266273184212267145390871850496111099143187218621926699896772979380813517148333571795165371923891508865392860236304740722339126416705841766104886815401143906965542640305033694038060257646896393459816810031614159494189271984593181944281643422145288577579551263466583823453309250578803775005117152396666306059032273479209523284046884797507440631249661636187664628533206767573602346414883000842209253964877432671350868947048554367028688875481068111494934312985529978782819886276777944408063475033895722514206216830092445233075127628403623781574209323018335617089842087074071203344466083692156010457806175488047432991792916760852327309869143245476772857331491382210792277230582379410400742905321593379406406952575191550178885012075969257218531130709699842121264909896166785387022155754032594729058959224506753145868592700319530558472232503910657928000675503851190101236899888685851274782235068510025811177925687521998784192483282894597524809576360438302510778027299619714153591324375475415343143425715463171777371643196426989051836874847676552445254254355802119871412948871485195201796280624122437077213821336788687296270572050844664611235651693565610892061949927589797768591360232363289913498638731127541888979407732633679704594244204451859581300012154820714043816524826605862458891959358133172019200616991123651925600710367572377654805573908561664832018028488988153492773056797292723484839754796149518567350043271240444457302907128913180385926717675621480199992130863824189688519608236798830455854868713037527883528260883037935782940255886224713946021592805691689997509538940541427522764644511489569086543752012625499918852136167558113509156790105076482045626970774877420914354953018589205462212655529655854498561403531592077810767733234792803135945988001143323394374418174904655806405713931649708988854252037091420280260997754017900758872543479962388731719874001369918698242833662837305407278481961112370474037772297401355046528766104195615086767266252746272887980462170564195679314046156355257539769089110760932675748202905666730601607488899491038246766630178090306742796621368503380225667241962893206238634628538190090643951522469904616276069566968131580002330419133891002390395022287475857949084298743910004374745610631911847914269279940535164863514326935705761117200502513629419199742588946023465989807535733930474156141642501992273490329237905395836148873147872115519778296829360723940852370069265475024246924102260840684488206795211057524764788980340378206994281685879980117349942518253841489071559806462)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [33797804220431612353088,766334372791054726303681602929624700947730151039179379,92815345869614391166580439444587842927812330527349,273244834823031467629714114,1852179558909848570153367345872,1852180768130816098759598709468,299847251927201284311653091,11329998275099412964393463802262602023036656430,699370775267771761683912191022372696924115417214551182608412384049,299839282303239900693470006,299849023030805142542392119,766316469351374138323410053400895596220668321729485628,257528946796050267701943104,270825949643542774012484426,6277847112922118721412423252622858513842013573284356824017,51428123447290714555185145266897151702725276838873117817183187,165507384894864844945265952432606911446,257528356446190116398078935,51427902869700111877814977652968211684650673676542599052008419,299847252864026974766275557,127330048876501739239925163350530160441930455417776320804819936841389553531340205419535359]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 93349628231699247472376387005432641911265941331510174851227139688379634029200613444656165251259722111098934002928345980354150090533727282361559073462532328456974276844533226999211995671804763193854411264892259342204362875020725137388364244068839405451603487415350851386238784471914680235326300594421824146828747867883094866257008597072155251029216883168840027966381535092679506400226487956365967380601944033115556660194882401929332218915242974487482240472420075547564365510813314823535340399081972947229558156656683954096190622603489623255430896869286529700305585169995086859191571269101283077426736577951660406639297679393662891622749819778916033301448217076397543576737866404237380047923904620971279778873182696091096271156111140308876585341004027102835838444616914608815880955015741154141693032293138678675156345399434600380684664144708483446607804259046709409293214459729533442815889662087634264408713543524347418392055876193385666174447938364280969808489310483346020901717635278792996125551616302868248676649343981043566436475613245595911081652687191377677473824958667160867628068614111457093043518348318110986981813117191554947902321436901036034009084941225935647326668679028521008284350195752454748889841588385970686281377456412088456048700187181751913847968257618059349641492156096393194233932652343997749598697478377043387395065122661348659755082363597704700010767477376782699785614868807551718904863906486028336140839882608581293108254877861664401090096891944404087459953855958471262173709811685367960680010604443684775974226458534602188559460762556564972246859948696901469705703514716884647035311267297250580870103944174348161618632198439967740743955492534252164712748185112696101579448402773286907510846827829170881268819356069483927524997222597269876486458750843242196363979319308650867364290247333568555635369330639811201222681310577661213747104994698420914348522344264155742928238595944918211729830840377946430205709624574481311868557111096559025414216100507407225449879940727266244951324316871270875348799427024728864281969189581651607837718328306270697646572724113417497513603335234791808331190965051401436507839487952526692837120146225584433643503330206927589216577673686825005748661136449359694882854965696449044448251482276376465910711971749147104490622896193845273525500994831800014281983323576400914469625308062214562812318656057993278806538151901061981608758660506833884357020953502544403506792504971915923439131393983236288552639549573723048704764997162106811760214073703449808030304272728672820479536000250376961501291845884408684900605196649876933336513062350277566772913107502360387661582994869973630884698020642776109065984892104109961048464325534441257205540020657252912150653007529706287022707745746095856402587758844585472186184953551237553272617812668692893888525643119729505520382245762209623923055924892246199760939333551976081455516563006596915405425695002048526510186342750160931537492)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [36602664190497867602957,1881894954818214494106166959162,2416730996874286876269943757885,2416739461273719729719708130370,295005647258153567938288707,256724425065185488922230802822940149465665027920857230022212262997,19797929612346304102956218670292056,221259253295808386007866468,5709682303027043301730011855023843929941482604,1306838495002627783661404677102453683690607,766329988286142733596225184973120937192611087781469372,11329998275098845205478575638295857882484055234,304676020473101509591964941,37634672962157171809561,2387028896198043255503705382177,11419005235305043135932224717868835207727947046,308304126439840662987021607,2981114375552940355938724453672,20447154954256502023191889649474858,10437859560849875397141090361725358211624475948,307093872112330767941442862,5709671416650001251754816520731342321277639983,20690494353107233696643382552436017,5709671416650001182430174320750046927195118903,231604941448699709517308296957816269285424286381927463918328806711853889494329,162184396282610839854468759461303295294,290175256083420963406748992,309522350427382513131167041,305885979634685230510120258,37191878787283050470724,307104349844871049873988935,18422615200298553850285640030299149463544995144,299847254161309967449890126,20771693254502477122755369863355730,20528274684314352480884928457842004,167502525319324692124102191981284433239,20365391421621940093055815677517145,1350403942564537838235371818387785034734938,276877220794718876200475995,297423793991242609478180188,191033303774046917936160095,169491742517500391765453805984781573476,276871612317917347922943334,1017791214227927064858658581561290757905919002899258740,2525618940281203519462140943733,7871364076895762482364260517120495680310320064379090050427,2387034944959824495105736056191,1393966071032216792225494803012890804493696,763344508180630834655385001966659083182186337988910472,6277865078067493693490851990914272397439422376170520190448,8544987151900799794812764066059269642330076483045442235856594942690077379105006233180272535150079]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 645801101022855781586423220335007217903452829445391133947382337645996480124062684490498877866680404550156130531970773995261857422400733197400557461524996793321883254756157699487974620010100256374822314307961069026577875934716630999547267453981918465235555615287328848608099337366977183745590203012086974289114981675450704959031780540400141812043277955310856723726435500406363388447051573401800883010093550369833254452722991765703904798476712918879524754909768542727679427811376798817449385788668100445242711944672619232953053148853168909952423756397959483474871975590992206961689727378844728416467114414989095280370652773181754760273126639477635072994185408443397839750695368555928643342717804941863670188730369099137042614426106155288293509505557720168518460442850380684200097978877332559559933030077008038932493950623108712413358543902913683488193663227446465756655155390445197567570025710674317426493225960506272249190793748512307927131551456284590409545740153360087364957348949918094944294596273456401993645154271695945332009871712792854675728080799767533327782696651595794134021856276935074992502377424092600004115055867913929664585520665758345637348967644742092252691273385110907265039071477819945721450920952857389315045136917410546285838306252100645959666720304492908871318656487179915598869600052572858630265862302520004705515320370702570766326331994681361917060157181770796526233842041249629995062268276035448146995474607537616984186714407355726010899958088787364970701257794275953026920050433616352515444486483840714136266606815734671625092604150845656380609681756994489160360233624935635629679246734400157416655491029371741964184751918800178989030404985958950313649113624797614426498957008528325090250535605436642068810806747784361608894279688852177339724589653531002082618806707528197696858706225157200893594266684964520102076210875322407128508890832169780464048644805833487033734132019415304349935271750428143897202197052848185958769567410419850783811403460675635403775262485417514751951136876702403198023255090353367903907131744618040897967295593436072810266167517742002882703988201653246613138667488331599960487706244168009154010021160592232846041495678592850242900437236462236535287557299784279759057228124310506207813400638719788471941107551288865358686067872270798605779000203563181255895431719469797980547863044700989455981533092928131253653453010774316090912037930015905460134302419428305905325454930598338141426856312117238607425510854955851322606017888978267421565054050199778645289756477711886146637635928491366175727546306057779976711097712905449154574894078148881883148838467794605203978479129427422809719721810460022235974853708209676909681388304263617556012031542572117106964924459142926506244377411979560544308413345012265260386065212944996105793277287328530430879525370280416819008956096781446589400466638474871229053698744405088576898989238557890936142582726801230865957853277880764009666259828131230043456142113574796570248943653086106834166232203547703661520944855519229017454955031533369708313267978255371162689484264657502694710361629764397686610681067764112185364212)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11151712103540825691087999020226725076443995734,31140950614475461434967,11419370053895270558379731935069133937656602259,309522645521136743473454741,33832327020621847998572786104049303,2270515502262327715239166976312189195296408,270825063190952745406733977,2069065681615862216261681366424210197323418,696981373615856914604979621026630468968094,309521759861241826231230113,19960278077684647973476274214411939,1219710258334838891068355997659837873004198,217629670238307296582966951,164843744809155253914886086218228833983,2466271569954772120498770583232,2416686261453242204630790315713,3723878399419406447471489752770,301050276248127125394169539,37783526022810445782725,166173459780907564964967657078699663050,170161711735166838512799811756113141454,2505867516734332337680407633615,6081678710073506439036131109640844150287663579880095620816,20771653636793704553844967616683729,37783417923224175550163,691536856232048340511687632346929394360020,10304662507381364878620179015966423,137757279540889691803220888449577798779914090847984,287759176754980183470481137,1881894955851250196423620632306,257527913670269359289573107,168162757960178548414627935270093070068,226096285172231957805473528,3451182565818722687919561474977880519328804975782065571346640857341714,33832327020622881016240913838120729,13738614884112323591213040940630983244822224667,11419337388782212581284063215409148429717085981,168162595690993362888447079993888874270,2228535090779595582482363752224,30830530401702795198710924717498146,37634745028553745440547,25962682755250377431154673724071716,57004273538212893799881508569539671062247340121893,257528208872237526721666854,126291913823769722112944677404126486315,212686865038518680231740483573186862892,24989077562166415892116873770606381,309522350517454505678577454,304684285785520988619185967,290177175950145438522711856,275659882268902548737269553,217631442927400348351373106,34535439787401395216179,275661653156333624854224692,290170534095339424681729845,470295165979245865286639419,484802275814621415383113532,489637979093079932081938237,494473682371538448780762942,479966572536162898684288831,57004228800589608954243950865276143049303619346240,2227012522899344655527664067824031256846145,1219675692970569363912616269401430289981252,35422018535405177446213,1361294976367178526699416910607175887789900,706470171562447216413640861775101286195216366611341134,34978161645170424454991,2495990595001978371716375027537,165507384894864844945265943636241456978,1306838495002627783660961901197088123166547,12657055529492652490049468441435989,10973240797101630572086985925539460442811178838,1355848463355920025909220346241205811978071,436445243030036248394866520,36602159508052907958106,1125538955407991090538327186141788566788726138115759971,89161413392120901211078146585169263922842333749094,124962604658728680056650990930579300213,2466273990020272877568820813686,103688871230718832227111657741396877177,12657233855728945638843095019822970,12657273474646496237167986518138747,12657273474646496777626333840220028,493264757777030476095954813,470295167204352521776537470,493264757849096867300646783,478757648013721317204172672,470295167276418912981229441,475130870554877429680054146,3921982652971325077480039915395,12657273474646496345280767196274564,103689601367738284494538955503528746886,14317927842670658970193860416030411426120900488,12657273489155673152846862868160393,16949415780087228147821484430171712721669726094,137388112438585531025461633483863316099275082047376,103690088234701664036984491982849974162,57004139652063299433443398268718696713600031924116,1677015193787782211300204988976565635030934,4040824898513681096740772388759,16771837404489384450591941573863827669372411801,103688871290144790111236274634217103258,28272087579186976259437047968483431309255894204981988714340394876156125083,103688952370260766705426626351935135644,57004273538212893799881506151097591940427826470814,903989920153189378173314027515179145054946141191741343,117292464925285614764157817613294519605855714680737,6958529484644803921095469570617027793116864419,1137456038509929202943579207727400411724737107254714277,2416734624242149630103517405095,34535439787402737393576,210377886208024209373011889,11419370018667321136125898380645036141432414131,140912285368183437590012595583655026613,10749961098618780020334642410341100172902014944,28272950397867754971287926150970860395157534941657432350583846504739250174,2109668666425429129697445158911]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2165060290146538166299168571595115720674452206185296150295319338789007529962963743414920509640972355580611850944311643573867651201896402675866256240434191028098925641897557158166384157609591279532861415751869363262526758724554824915131326441007858536827076851227641527861966484286662977904136000270849189259496571719670157102135067402557542753651823359052847791371440151022777209709251628337889926032349131454947065853792648625023019038493050017003862630688008425717276827670732152759112344626727378069856705690075032839276904497565599491319279600488207312953407792664439005489279507328376840420152170792026900904369940423884299139341480276192727423240430261140368993522058805553891680524638693591332484620378819164449181308600878362017446494444095322339912079120946610089644234526962727545378661772703785474331779113174512869308073650875011200085013073026316612991928327560778591809371899433911156176788580814260415083903995609645181977767899460439217795613137721163826491662278426315919504353690487113268723861395142026644770757568673631301872022509675670079951255011151476406709149577006077264782481230531568792480585335870715763877103372360955625842152998225162259224112568916281461780721128982764334229852311574892136159822101572281217325328315823946309535189836967993769095233739765876617763050259023542445518023548401788166499212459901911125823717423494552345083789411751101583112811642906897877727352901130007386413041248507523231810692750613405955836199047048300949361693890296287476829614532736504396166234156856380090022943341202602184161003948474041815806520645188620552335543859078370379682747939233589270131050027270910952386885035453804653522248436502419595119817179524261894881141775167089389210954407505190438406444892597293838028763334609776709142956010694458943468246578174459157915122993510639171575457912596801808666427101506708127554126188818103377032872038487492939946710879667724568131164955818150984623758839606880741173005440349782747735848462997447380621565673979873773670909919630428773656307790964409171458562013248246218737114137880512858102416781680048497108068049964055321640300285670279717620102586387804275070439830118044778397559644952304490044885072190437118353917102176798275159328357435178292964747639753198988920966064372553005136540290148221867383923448043257121019829333773441097799739719839917581845458210673174156987109596956975375476825855479416968805110723885716380262264737566842799247628565644235583897851335377875619846129474374094893594682594695033824663809335885554295455082762561921810763067202937984738953344930949184016144954468760940731148179660883935415920313993498142480611174435906124588157281162439478764274884261348543732770219169947421930743409482730387747350515551690962015123298160271609315201261141597918951440243957858243011354393063585825912462759896637096162228725909472036889589663464764226800407849852891574928069178285539491344265021165017452572090106983539504309397185312765877836441434328125986221013704813007764901337288675096468856727783544399875886928114248574280038065193466158691495236599151422405029096207663494481761359143102599044638291116540263953403038528970642365134127294672043197702646397844973235840652133712366690501139950663561203019767354931344960095798257715957875710896911688943633764268343172876752048877661114176918564250065960125850993595400380)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [757356370061733656746648461809641324837944386953027648,28272087579186976259437047968483431309255894204979569091795720143180275777,421291755142707983881087531547967302067846599826736201461855559752,3179184782133839126515875094601,30830530399284500837718460707807306,93544669299027679888627526033742142676033044619435,849427873428420957952057017859369429246124,12657273481902561029092044146876589,30586943388243852857990029369286840,46493614574547056394848435049817601037232263452440686460202794441358745787,18256020822843642162541021239320889,3451189148037917379835218211513310625870950441561545722759774458487134,33102437573460368920588913474412895,170161387038323221750205428349486899556,1393961414433865477415498402029010984771942,2347385801311392010981060583783,3050356800613450082207563686249,2505880815361123995161929884013,14317927847324904254923858316646093473595564398,6958529480656470540057106054500625900047737201,25962752021863400093065534578925938,309522350427393520863945075,270822703088575216857522557,170161387127408960675096847577988866440,3783299521305050683868794790281,19797889998264751588655474400469386,309521760167592153471820172,1393966072005901220726263573967598053630351,278084522940441689919988112,278084522940441686161891729,278084522940457085498696082,278084522940441690993729939,2278080503253122459715570114964,305885979634685230510645653,2387027691404276312178948972950,37783489987423336538519,302267762221753456221331864,309522350283216747520434585,301058836402119036642304410,280504588657459513487663515,170161387127412587452267461089361273244,1257893372483076767402978746781,3486192698523052831414101713310,20203538195173783657722684865159583,421286934304043296865180844113510805393923941309562251743123612064,1393962083591578683029113396458786908938657,421298987786077979595891038038898533776936619765237185646900945314,165507384894864844945265943631678054819,10973240797101630611707111811769702385456685476,466978643360411378937680118171903883548545946309501351,466979008824974678504496718307352464721252800311206314,1260175407458020009634346015961434478114305857215570351,156867727846904408840717657774124081585,231604941448699709517308296957085340017233127289211214442413608078558945386945,301058836456188620181381570,696982703006230871793214337769265763066307,1383056430065777002621748812219277913235915,28272087579186976259437047968483431309255975334617984436311139085210919374,60665736608931245547567142972338997398815440660648185039823311,103688871290143580890268754824078959056,139214989479807300663704988594522876602846368637430,103688790101061070674308609889234199031,1125483417096892671490783411437086562944269559995736569,309522350427382513131168250,5675654633321618141956036462973780819272488816772780144237503390065151]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4578852345413592676345608377815731519376405127930115208135162283718199599644265791341884131074672588901622058534992423497890319302786482848231590925921119037003505834598204042867625322160484770975024696902802851959285603572419531601488510933482910999160468280260389491195154880801632041126953610610506511608735534673636909528197452871344295528246715834283969334182232273586709342423192450875913872455850729993552321920776169632467105964848444822695545214263076536361076197310085494275394302589631467817270989629253190019201347995213534442385084859182487108859708922685252456959636133943887936732144330801713609766760663657300382712507849553827598839698139676261798541867111170552745841489302608437374706692652237965055187387791951683973635996178790602582782125629875216578672259220130128810751181573793455048862462224439757859379146444464861776799532967798854288260986726084113829419503970283214848617579726977299241728132855629574188631620321501912376096871149603388375934215453686616956931410442129506494765046633549527875379432746095415746152178834628492305202383326595288257793708327888731185221681402478509394697508129255149220519300720401447924401009487691545855450433648838680826614371426500580419316942050512986511341102145848548241325795931523918925177156262410575457116806808359130423096289823649292734786724163712471785069708714550530813213516566793911092762529067123394563915313274255596401954438995902017970768251326862927872025054461594025315939499657365490020606957352616581642495857952783713550464522950319264709472050963899773063096564269343357444816134200331099640755154195027449250422079385514379234938008507766156958130063415770462085412902755059709420287625996913705237133608647693391626829191102757946370037252367518190709636220462929235415231676876443433614986014171162149192388329838410850025153606592882776974380879574862263235241197467730956548246523203937054132617810648980562014979433758255016624826251100765171916138460031792507246252579710541646104960432199749621446069977861628356968852410612340818466599224050190886013447746689715503539550025353371773883156267681027761692067013218939191092749100902186140968814927268923398339690164310061617272487003163806239245747168416664514727946624100935630065315327565123240282059280889987992271650439285592276993321290202498780261607213209474911492411643122476972547235950623248422332372121814624790541243032654401554418084427534425700547120128342506798118836535026060933795007882463825360214354918519969497202177777989500867187081321276416913023750562139106586606040034203492569542129268883305230809784897830606898621180180207271693143037109856231664116739562392545914187494325539742003874036600267694977334249549586292538853020728996713817433122921068455923300311281650125032593687321720156606226003215345801743883716380533956314552909500588287544260426664275973690283804204161605134598854172941885685199919353107893622430431209362484597800565505524748466868437851434904962048630275271479151484660404404139079790860790999683347179955894231584409405824529862412700215100008749918127401358485622224732283075313036684896242592)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [14317927834031001179414994650882482255185093128,3783299521305122719464814518794,305895129976414305964139019,849429202413146695262703191534033643119116,309521760131561158234907149,212686865157380271538707378892490711566,2109677132153243793020435702291,36602375933722696131093,33945864616753132085784,526612884970508595025253431080764622536853042674422328730091135521,276870726549887653323350567,28272950397857108099420536583728740488061775168634059018731215102419968555,305892030851352330064142892,1812540086963643332392595104301,36750364191107796836911,218840516320954376820498993,36454369571815103013427,2109677132005669840430759289412,272040927094223846230598213,305893801954967168909976138,442483380261466877296321099,28272087579186976259437047968394206548395554352651830817709609947539219148,309521760077504773130822468,93547122402778254678649409781399853642516414735173,272037974930653506043421510,34536232493501968687943,2080055731869835063316160683557780145873743,309522350283216752083870544,20771713123198322489190257431290711,301058098604442262080201563,2278051484457920588011283555164,305893211515041622128468829,10750222466051739950345990006510078870774752098,84416120086082913803342902408424956772,421286934304043296865180849559358228880962418565979573648347767653,86239034614556544972368269259655918705180991693671,5709682305021128614982271691762444252172264298,85080896392775852466333774888106894190,2367094903008582612568322843504,51428221706615114286644031027101342555106375182041733093827442,2505873561068372577624974566261,301056475002731200464692089,20203637279947312346953156339311483,57451860508437720357186350949045478450300972969579536705987455,64482214517932279534014322887235009916750632089169926948791181,36749301304219056874383,46493614581129275589540343033492003834795139559526395380495965408872768403,301056917940763950630970261,1792736673555257954053372388247,301056475002605855333819288,170161711725256067742652086165076583322,301056917670449016942240672,32174923050122514113445,2416686261453080042056167859128,291385511113531983544591289,88066000864200967174638616466906299926921001968584,291386101679666072031994826,1393936823715943456471849681466447692178381,11240887867728256740350239982470165299008545744,20771653708128592628968838688285651,92816461048457704067845567115168523463778957665241,20771653709336484908436209896661978,170161387157175132353114113316223853531,301056475146855184633570268,170161873994417072833907209797783921630,19148892559436278196838612664722401,278086146560290297763210210,9318494837317679922407634543291810925690644145203298509801,3050424504739119251528302044139,20771713137714434011355226959651822,71516099415095847000733689801476717289330547672445714677900274,14317927847324904136081614545249567292070339575,766317930897634753646663137607453339489840093444580344,31584494356236704374396176937805262934029629282529908371592807887619400703]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 514123558643793202482985338995928710019299791147642113096248422052647654671316335874999202423910443619441479824325887728604929494542184054849156885907977107540486892559438731929297488373814927561940071348274799563242133897636638118764398381984283080070415612219349162740793385293900821299102631703071307117450464469259736424194237575338193476482238410450429348412038663516480065843455235867601892667487800849889577656528230051254719840996361268652303726468290643835212020916916812210426994215776599702969556504917360846697217056628396368143623162005759912088750102815667394719284401624668214679447400964229463023836669890882814709602422432494723157251478940773148331925765058962454322293419174165446152518764984112756271991413834921400752971443312359569592382012792304932581466785774921027190591377661608652951848350441409794814660842347413350627561630560587919012803957104192435379327363615467632357405763921541968460529873752140078281535019319908050372246275454704735211526301855308285613103384953941762210515612661029510907660487564941834360355112690431096579542663881268269874379566038717706953653268183031082506757975921683073085554356970999003731890088718481883279258740146137966270102945377173387943912477486823625420007903888296683214040662685813143516518546131847403825809992747432335650007014847269947254968060913354746521310854263710979895847350451854366060308694208435854326260731527726747448878187043925319594623383494530550625018827003886352177599394857302846503249290609749501476714735917123569689552998368951002363860721812924998998074676792426887763685607603883584384165417248126592681099929765701501615080039259658917778998474225196567742188966008400690939908512862840208757951058818059037750145170640187468404694271031528021737382403521259831370510150223282958812339317570931184948726416839252625586901632469810010474640790615347096010845046742033551200050834411336156823948300448982927428371383506410797628652710499333405580499386846955888890275938094266035023691275646058368167829269257094614368367665209032618842658922339708502616945145464453177868071893223494129617739996905608458929508462793795767347526004898772474743568592449971924530745452869476358836809220462380372507372094846570836235344248995847084604893590703475169508041043359582140307282666342574907075104274029845813972261711729067157910523977166258837046421560870537626011368231270291865921014047495295780724515775345758370296695570436117984427479674064560635805500531663247873024002401500234613649385507757811565186116904908677503391351676200522762030535715757931190218669514141736787173167328315560098206467323731096088277257723770935674573103868820986939852187833088051907114692205259486576849232411322168120822664287865776464523937064973835192718746126839925919504767823980652342489403242909923894073824248108676192690337581842501955766839568528474657241625476552407182345775788520456657243052399947949990609413246341496219583453159281444165443878687586969464771363723663827477513064625570221390620904116682922234490002581745178192159684757015565023013075654672148813032864093821683332472220565283948487249410393031375922761870505923428142479190292815072868407205887157623201)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [9471459526962914400897443599166796685683151699865738328963511285334723304230784738316,11151712112846476792593413095096084874974012429,6130727549039081073769822653080796456415787582616570307607,64482214517932279534014322887234900974399511874987926638961688,20771653705700409786169406417413149,17282405734701847131815417668838430,19960040339997728289533482445874209,2416734624242149627904492610595,162184477570773288781391427703577388071,170161386592614026819600209407701296172,696981374021653712682104292167166415250478,153541249877776945520028199377123025967,15543189193407972955916309082550344960149534090206309141663621577077614857734081782839,2297877872327701888645745255480,19148862829525290209463524674905145,506862814016546059298854201504238757653618093347027777642088408131,2270467642266004426048732113897487548064845,20041140299283315371713090307368016,2268133457181772439619415974996,138253424055277602900281511748932871256,37193104124863022015607,3763492480381408793662777599097,257527913382010391804912770,10385851615280202795499763614622855,20771653638002630373481587023946892,51428197183672841959818001898172413735310475457038416979305660,849425214404512026582067028584110475060434,849429868568795909871874666670805186553043,628659074279295050436014347696672207442204302457606147228860032214,252695751770303437095183590,2515783127634220369370667689192,2367224277700580852878193599721,281713662087026933195384042,232139881090439204602029291,301056917940636395470988524,301056916859772484902069485,308311358410126099634595054,305893211622991661932356847,308311358338068505596667120,281713809678897149322863857,281713514026588811704542450,1393962082049659991213881770256031082751219,272039155179947862596134132,214005698324057613212198133,20771693301650584087670920284349686,156199705988197485879152857129975424247,18255842526834626502712636761580792,20203132144785936688306151113368825,170161873380352871805903853521805911290,754365770507542629580538262098328513012341925707818235,299847253152285948957172988,1393966072005287129930490636430368662496509,20771653708127116366963800686863614,2515783128076942227139696928000,2495990593821332564853233460481,1263255766827695813455123735332400299156738,2287990063621260684822225757443,11419370045916900747433605476689468081352615172,164842446299156711568855973828886406405,20771713057915590144005162836829446,9244707590550932302453196150799575138665881088822690587911,20771693319791407375676471205831944,170161873380352871658059684954218833162,305893211316746887271163147,170161711725219796573844655147236336908,92816460988538099778636460795671915863459563971853,286549217611292103064560910,86238945395231562683230582786031555944873802474767,301056917670420417828758800,20771693282307770973836853489050898,20771693319788160748719498324747539,18824344281917985852681858799510807,14848397721884069474771456943334680,1225138158989466625163714499371448423818521,121638804423277988847380559706566042906,20771713137714435128307309790143775,4129911850349087022102288147744,170161874024156651538598299407867454762,11419370061872261591359241999104783588673856812,20771653708120032312829740883780912,170161711735163216900429240325731394868,6032590958259856784240503780902439337429537894299188733273,736399897370296768873580383420837868168794982098806106,49418004207195105839573561869632632964841068744094777193538908,1350403942564537833399225727999505953957214,5621570180494912479246448661787360883553411983895025667072541288342894,6277865071854416654956248658354870459573479391245330425313,6277856080696165383832729350432990852028712495464718411234,2525618937034234282323731162595,231612340134270029174380808109250413480677803571456423868408046094255196513791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 451421734061221455671993146617462461710589562590774055260154160510087389753769018037795092472842695766921892838893600222335436864411621999390133840836214276955624497544697441564387893948644793278809774970387811490003895927518258120417364300264739935639467816492621892222057782297427262748434770686452709817939033475138520731849635663158625445079399780201590376293616552208895238528565456822115521015622793474023891204818624556826489729961690467207873196852488441204183604734266208857083334022622030292346913391163032681827748038068844260403819358798875829555284386165797666624997272440153087829334878194395963236539586170264568793397539114185230542861126689541945274806559961103936972486851397636984551154908763936777314184354276627022711592389590743526590118409587317101451855614276375793131943046241646971389740283442935975840027276994638431949883191895890346160465653880989164836518499717653090124984909811676043815879039799583035264185088370379277460523871694498579696738307804602445814491038775026327907347164149156189599304366646052941920199335593788243031921516500998858747389296041850130185839733570298387209105579149918755311735310970429949057366758173995439455339994662622554285340117326956309298838555456768076192749153348344235077900030240053874899666406184731818234220731866054373892888846759691753652878395370961559715125701064151880739733708592491236259531687157881337044991518029846642721827983189782268674006897052717842920687149998214539116760716908573136721584093170171392731032895391987744504882522555475457584746348117091807364433168454138481019594496600596892980770598618693488196476466238304985916725321650039554480251527110580356736679700691677602598335547693863303040363415704494158242801219086705675119402760819940916894565469897205981469216237597173907868676058066311484224036010534007512157039732947209411630946526776790813757855720013296861515723461272873590649301230845431400700724007529343073786378858752435414780418785718923195564457604267991831537991552935582916990684554673089844370837801302034668418832951667200354852676681213289464535648829473005189934379187544441532483024225475959456818857007171795214004653755953018083210833343293995937487152591795838012187737237062711469075929542551828360040436215275935112783118660296404995672966802370546037405007008994877691798576050778316339678170629105459613366273928196716870739040270030216897991808777990711080497056079582210999605656664155869902433838176341184768375644094040033800090637936721440707672161935091641649798732195830416165348038567660893155728850804991887403133750834112223291175386243412805499389302910874321911345553087304696758982674367245713463754743326442659866981576518849305712300895129885765504109410725875242936111412974249832684021323353426458045532838838085019119083368018632252351853875154489445909485377800995714802195812390472838441325574930381351212473549937785003883920369500217672822101282376841565143115178856489247144275791718280982387272843609856851906752162704515684294511186964249015880036497399149844739784932967493635156550217130473980180790242691366487856321791765865175084487611330801496748455103914736570382838937151008021235168222954320696998232293006905593706083178588469135963326170592159050193187979637558293434075013)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20528096412484590993015892974904954,1377629193944324574019393263482034308654717,93547479214701431168619674352892216016300510422655,85080896392741996492780444898810439297,166173459632335415518498164853682611843,25732797665008920257890925219758734847870740827736042707136389367225788048,628659079673763162633834248751207851000522055731429311174516024988,149552997923518875142054992592608568989,213351479175073726508293563716667057826,1143442349216447470333256724615200079164229363149186727,301050128710196735666792107,117292464925285615656583840173968018259534771267245,36750094003724708783790,20771653705709264727734553343305440,84416120086082913803270827221932484321,3486193909219849949115162044131,670544265674134398031569930539072073547965592272512772,93547211605759048801142002520640975757804282193722,25962128096456822802563099506812736,406215605348722648052934465,3825492035178713828177423542809160355826456352767775385410,11419359170177657976449492925188281895840786249,14317927847324904136111838281089823963630937932,15173054939335924514965405270157136,2535607090125460255773159204689,5709682305021128614978644914303600364648146770,170161873984468820345710900051186689889,93547479318149929249745818587587388905364577462117,6277865060162225144900259767428297893010924779494630631283,742385840693990145313567302682274959266196385650845579,93547479323594447120480834003001382624272868845496,1361291652891471547693025287542723788548025,93547479214701431168619700949260247538142353958850,766340949726834124133332342536348280639089917115115470,6277865081356586083012800366786623266492590727431516465106,28272990831205335733484664174880392009877674592476402642378553618984740860,27831211668436085593211351145975511192285852108309246082211153056258271231]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 916470999955955006596416930427176774725187832389133509478036765583841890858665757832207688700454981369588031360413465421929370764275370372538611702988581568856479421842107947142620719937367894806121956432840620274898466460258373070203513443616383524518730382312586486832973311765922755501400787300989638350799895076579068696473767884871449875658749349548086678793991918638354642824462896404224218864828029060212003610001091390688669077767876803119123953511240248057982223717825032148934733612976760998966183415671433093440732022811338337538434525784349335520526044797414028974299125506537151725735173369235621198778650025790994365824080825817253499728932455916003137093109636418511595878548806432660381806942987207559779110701182057866539792837083228093141511053551362796627131423848085086358940956326449533906727870074285002042617653655045406515550145145878228784658995874976187578679244487363330175019194848595921659611605702276337088355151882167804612292401558388139501588190532533194853914857912671120964694050696080663292572516292325726002918868925558096816331174117971982829977911051366629956688077487687342533188611524767509253655251894681440117148425121217294632498189381416070509114599468355470252906571478919361837313662104409078718379915795558722138502537623281650850860359720014236928508666609112428640041921786126549275780355594250866631097445114824635517134110865390656750454603829446692228794773525505126745621874620215142785848977444504464424170301322314591484671994260286420586219827571772671210308951857617729406416718446640609863171543331648296692095873249851401238437070488103090697406339198928727437797512547667357833674811348507922459457005261271229000733529771818525483515147818647472189472975322822805375633192927667100029946085402310524302734173709518153789962662103173577772548955312029044137539324384138869114299860947124137918973782878288985503652818850497139538413736481925702896519745207043846800860386507336932847468215241884500005850673279124771639697813506742064400888601458209049929640474277926601562493608151688165616234316876679735579593020615896995917479143541593713794675240813060510569443374710531259697946339422995889047470393257222562960338485967074163249141563075397895706694216358465337079402011000774367960374742618030303711080384609853773761488691900336357426861618791740539179596289965598962352064280318963158562005680487496013162065233404626493351557565353508371556024623717540763574410749098736028919240720555417917604480214730132796256439829050831390212359549900426472441608732757838195437086982224040094428710092216286439238176774353813555202725793112390653809341138491196595428546898176820483516780780850970582572467298836887262055469910939448847729235612315441906136538841288615949992780705472106723964902637944196681261278069370679707665670554256520194740286966698830128566880629530392150009348402183653368028680447507651024485711832221095135339273967449285175556984815576601837848012308676948625567178609496448048)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93547479214701431168619670725524461362054280652862,11419370021325858296950643397544576072727537742,3723878399419406489255348447311,93544446264344463055644022884395600175007318026321,18662085013552287126966349375350866,2270467642022338173550485915960409538209875,11419027014041464830124499281970633466023127124,93544669299027679888379824373133284956103169157205,71512568437616099454055405333367002060796417502821298467416155,797427327635666638022579921619412357108527134431579117215712976739706492317602837995706440271304430528610,231611567192600728274152788479502673792747077916443165664625919303596815296723,766338392098968795053225486068548214047985850947348770,5709682301696273456530777796160423772669618471,10304583298561663656052465455245617,83564603793507788520748314376474358060504110410272151243204923,51426627722661535127900532470961926209858182456691876149733695,15173054939335924514875222767970629,10036331801765673028636668120793135121160481094,42076496919183314765582098184259621479718808559549307635623146741132306895,51428098933348371407470781908180192171875395570778586821306879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 21295696168220800397961396726351223021040975770621862936082242727439090281515207407208388109684366071272685614473302015449483776769717374084209707017949404648007299226503148292089563649919504983737797294230599156589974360257462625647320861302487698737864346321950675224371454060700777286534596369311626982495322276516382027988646027147756932967424719127024570489390313155861201328403706979947492303598611971320641314446164175564807601171089303510775620447382380950027137474539553093434616379838474017571248638658743616506784431963592975649050750792613056851173527239656887742630497342719303221102196182382418995480174268554116686770619831428843812392663803520728493336603900591849774894711479237918802077932519051461582062338725943479576165964605178555072228610582874065642137481874909187695274656944167326231571993962253551420132105331678650902443129118765211840828189107776077739638461521606559159361712251798787950559276592520274485613159855617191577511375167576918103838314216047857922058430148218879733785631643829708010004834469823580971755592771230204340169344782592733066980758608832671612014204306860604892283907410840488799458610249776393251718783778105926413208328264917080051538992348844173356963664849328536830758263024608345444000539419815059269169166793251647575587283010400780690245348797702617917586398373993639518174683001385744629874882520128724058497555228592556865448954404963744766247102239605165324455074609911906805450203665927040675922214731640983366052785622223027078601572639742627527761055908089824853959043637853420400417442634003220577877585309838056721461968661591167633226511585006376695288898342682845559393322943750020009494666406662461348902654482692652767638546227865770047215723955333115110407997569232783743289906747907303375276329354375248640658977051650421736645844921156198799860109143582917123617159638969672278981545865130455242902768194588058750594436446087574243577157640907542842500878169984091257022616030213403686001294947528607161228002942806895288876761662623941224354975170367533887944886372606939269054114681455925349929339685203265848049553780616673501880485146234281203491491158486019352203945116621256784777037889751698175395301647131959137965397823481976000294773724817549928425657179285041243882725037876220481008615353194825568233153585103803645925218410764600858876638577850375165518642736749816559809401671134933429380631628844541499633699786722929153856206264839454613020879762534657268965429599202679802762508184137525057543712969562627484818462862291893221688580593707387038741581748072337335207316856088906534449120703287239566382149580321218364501352057872201221250875274723379524713257432191852820927178449442395384454302797639325765224732119155432076045659310953751323537392896626990078498238912157730687289586634306807540310112463443226280352)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93547167004268651739895689212629494236909235219320,6277862087835054424352456389213035703905193354188261567363,2535602249994620945991266610052,20771653708127116907457340433640326,23192892626213069934897730230290521365963204827762173933025255552295168403470998612881,46773717415497865997893809079955547256299849755538,51428221532991640678579462541509354912912330767698234182609863,170161711725236720944699190434811751369,418008983007868888806557724653634309963257094233797653752278035408,745380822969044437010872450184744692603947279417486298,315254232121980367601996087894632356569999873136948478361012422265402809144471043593452658444733803514520086426561535]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18338157307182152507703003877714186914164406374032550123914652273987042903099794284885796116658226031723822955959997057130482512049362796817014184477877593238854506869191704248552084339436947933752266298354114550945833504946759558156274400708656363679152108553649796691924057851501916988725904300560508091827171308181555588806584167452528943310991085148556137868246958360178920853874496514213924945390795693797921770801604755576540782756025919495809676839308487695972265787095559532048787214671175719492122662510676440057573763768291835446772568694893791373589604312998508210341772484735580552474447186845136858031211631434409264156002889160452929482320833409185271163627914219607270826074174015959189515965378155117535558252155698999753501704057837223639706414175524985634901775069921702372255521562602461424152952812961630070545071954851051668806585925375241765840944085939032087519417286791197632298634240215185289441636585872008867663831558394570348336702154513197139509190233993989429527350957067633254025587640068312081086690739262286764450930494301710894769624804215775354908080586191558884597844701807819794537738626552073936233531415462929059018409097591850997540690043095432731035385188551437596173920454740430148837791275941527850786037207171594720825521284200867185111321267000574722768382720649145756969760103620698758502618733659523348554786355578089277823408486218987820107762556114568193332425910909593614888474098462733052814191284602772591192715122208470764187997336230521079230016580984107725832239930441393949399402571741952160796705544301468706946958733466099946294263389233700467201281833342059027545724299115015672579296388069122902932083258046405640025300189248433125837066817466364978588021790204416225643148520268407085154040927195268127029292423234672875036285485267468125908443609426492830990604992622515817242766290021345485381818747124136728451673637299949247516454570918134739028124716867827371575369967115732265667359744056892199032143711725764936075768179761573211560102130239775256894767881899904135605816822003054506356122076973543607645559137912861051204007108629225875185022110822055329434870822992969943965414516389621148350493019931555696536519997905747597639432913044762126122151188656199681690191613561279173455994624434825512160806691236678671616033763627750346900607417225270278565388227550923225726793901503842080638841855433066111664055521856219028026108203453056751489661310853749104317030067677870700828567316432540108371694405947777406302120561134093860024884504596552344258083326405367097224909311128345243876380622733379795391837844133226509321666591751163096024766860035530404432148245594395401374961599613305408003040373041394025509340685670397052423089957884175205561105294655293676226237677147192549419318033173541770528495491877853816922068894742)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93547390011720637046127104569812220720524295023717,766317930897634753645608135342207672783400104876715492,127330048883863577310192333519441441682056514137809978871596856993743913649836215734382061,127330048883900667957735526104868220069203090344768192973520529656885758484356216795311615]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 169482371215246519638738432588779261944250081505784059717776860197264586254173653470411693054124293293381874381044815737035623263366942241237380307750357526049003948863450996889033360550256216088063049660544171897957422788479844904736479367734550861098476146306143026585712821533622764387458042201627145976970042790165767978574266828635611804750336194692414750619777193493448249198765324046006661022947349180934899279360820991725126354379939685898186973789607873589702780578157760054411921022656825529344732673166291631691351209937527886892866550821387298796346904821931323211510064204273158659467562983367687810975265290725328864761552803934977046774062763622373024475677035346947030238662634093216258024058510726442791474835312192897808367916258017536386950394564206790018349756080394529944694488347877223212512844388861613579670392217982246696382693461555611569747834532202844814600432539103697632097687003939787918143484595406098129242403517274539879048822571092702143986284165986165158283468559002158933304072534968001157624219470754542956313006130962148924156799900355445916393176665571683792510630115442404676531690203306113076017704547885999050820398901656231598553711135899316566356053860159203659894854220632159537469104163518714367889081723845479524830755510633267557583248253021617559025307247508612238878778966608197463859165255211204235816185650663228186893471620598925809649994859741931708782860735538578389787536098903799343784348565746398744603026779292697848172937313569189404442711674065726255799990609266944471283281615747124972511127168534422353089676041525021242870248899802697749709399211988597522279278055895442457430015696022893702120251135259567732288665402403133537808190266556090296298889734161065452302758626723334635537103724948252240578356232670794450330157638471378703808563046119331720212784516496332348509554724559298742713613267709705652178521059239825468068647748423763975875242487899342639603271403907458929993322168107634067609349198768648858480187497588768161337795991297743556805029670843949377188712084285512477347764201348762186927622706774666569603368439491908803742567801426117863533235259703075155155868294007458328674533678685133257476151778441927019081941226295568917013647527993463763795789234822069652751322560495261335162824085580834324333257141004205547753099900749058751123571983534720756992543814343293686886824748437006036595999867080699500380596879873028282432589977723075284693088927053328367439156387153310643579756983257789607268390236177756344624529310901707689691314955345643347618501218323873996677915499144304613660963328096557095822979692744368354374100227476901422129395108974921369781553470393212499046491811737583111020619672175830073592595748938594853091672532902536290965094197642709)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1393924196049983499771055942333889956949926]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 423 s15 11776 (Replay.Compact.unpack 423 11776 9025979096074080671158086091280266439778679819059031691746650413268028523567972746496332895039453053772113884083680087195300803609181253150994059318263163860992454268807909896635192536305484763471493155698241186869726996661022361682701241244803528282739587790583566309760367782433620833652817170526903966820139139062945145256005996408633395102497805028338469492504595591527333754829548911163597081585157899192957034743499158344333012448103829711376248811557398746885282073498947576637749866413905951812798559028549184952611788654710102815360675599654056232533432304989439666363384598613119691547139667804955848371036912473754638257718424215376900280666784615413480121373619291915562811615119710314536684525709786626329038847879614148192379881945329782956055146946558272140648256744935505285030543278415452870612006369233616425758983315761450783922444348617998723116204638783286925055816450096403000806170065620495511480477274285362608783494980410891142495694742670421678649453041215677225794473306555206578659650556367348119402746349589933326332221576395345691662792843837447929364685301904744111490965478077395863553302472705751185640365068923035228937811463656259707806493050444118615405148864227813801509065380790013870436722638111382790915936546705003409681601767440374564234063696425099200282468815015603740660303715071967562537965102396736147774236938984141131921362024592042472554951389985770354143810536255432560223447096948320695111699777716756888586651322688704431364733111301984380066611066347877492324707950784965037877979405041897355558468113048729353377873707456114031354850260220639005614697800893965243459148185497022905028112690388479197999312218106669153569171759011255345769357519133063180377876705842732980966522463899999887144893327598335244085668342992155283649014948069950676501548991281740027994995692795257099713706140035226484161018274838252607838612446149206673121307211363986061845133644936775877047578519099661081678494711014034687764393932192352301029475525844751978678627828696348130463010193573176278712998744480650046439169323433832863336071010480818863861405742375278791214400105312057965118883138650155428568498264697376784442856643031652921311457991688080143860591200634409049850206532245325488802053146113040544103744775825875676326992667345278160986116884361478906205887101190988753758716196224526121277663041011335623363022958274232890037533298376382074909018673765738039525055979748155396582714078742444379613973721764831788149042130808714852931899239222825909644610242952)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901915427555878881957620146401433203245056 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12198
  rw [show get s16 12198 = 115792089237316195430448824996185360901915427555878881957620146401433203245056 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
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
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901915427555878881957620146401433203245056 : Nat).testBit i → i=28 ∨ i=40 ∨ i=45 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901915427555878881957620146401433203245056 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901915427555878881957620146401433203245056 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901915427555878881957620146401433203245056 : Nat).testBit i.val → i.val=28 ∨ i.val=40 ∨ i.val=45 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
