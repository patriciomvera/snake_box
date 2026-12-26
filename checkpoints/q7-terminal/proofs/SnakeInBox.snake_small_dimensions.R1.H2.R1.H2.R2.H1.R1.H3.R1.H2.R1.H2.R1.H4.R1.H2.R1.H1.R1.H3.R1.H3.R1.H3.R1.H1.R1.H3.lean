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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 20342374440963))) (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 39033266823171) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133315338245) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 25840603766799) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417976457)) (.fork (leaf 97317584773261) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (.fork (leaf 46732801187861) (leaf 99516071190675)) (.fork (leaf 117108257235091) (.fork (leaf 117110136283283) (leaf 99516071190661)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301523) (leaf 100615582834835)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 7969714099905612644488)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 50029859676187)) (.fork (leaf 50029725442067) (leaf 85232590957989897410068490)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))) (.fork (.fork (leaf 51129237069845) (leaf 51129237020685)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 52229017165851) (leaf 86441664369572614550798358)))) (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (leaf 88521357582479))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592727) (.fork (leaf 8191210140627843104918) (leaf 8191210140077751713934)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (leaf 53328528793617))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773776)) (.fork (leaf 1335331) (.fork (leaf 23641983311875) (leaf 28040029822979)))))) (.fork (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 124805778268291) (leaf 98417767637123)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 55528894275619))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 99517145063587) (leaf 125905424130211)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113556504708)))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724199971)) (.fork (leaf 56628003266595) (leaf 56628540137507))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 96218610196643) (leaf 100616656707747))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 97318121824421) (leaf 101716168335525)))) (.fork (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 128104984289445) (leaf 128105521160357)) (.fork (leaf 128104447385737) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58827026571307) (leaf 58826892337187)))) (.fork (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 61026184060971))) (.fork (.fork (leaf 61026184060967) (leaf 61026049777679)) (.fork (leaf 97318524510375) (leaf 131403519221931)))) (.fork (.fork (.fork (leaf 131404458762415) (leaf 131403384971431)) (.fork (leaf 131403384971407) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688721)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 132503030833321) (leaf 132503030800529)) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320592)))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 133602945179827) (leaf 133603213615283))))) (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805)))) (.fork (.fork (.fork (leaf 31339638579221) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 66524279119897)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1531963) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 33539064504349) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 1564735)))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 140200551866543))))) (.fork (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 5839069255)))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 48933703852103))) (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921925) (leaf 51132458688581))) (.fork (.fork (leaf 59928551710789) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))))) (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 1712209) (leaf 53331750395921))) (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 63227757764691) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))))) (.fork (.fork (.fork (.fork (leaf 48933972369477) (leaf 51133264076869)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 117112149942421)) (.fork (leaf 134705007239381) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303)))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 135804653068487))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))))) (.fork (.fork (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 53332555816989)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915))))) (.fork (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658223678075989245982) (leaf 123710025195735)))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (leaf 106389051217826615441096736))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427)))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 59930430971973)))) (.fork (.fork (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 128108474425541)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 125909316706469))) (.fork (.fork (leaf 134706081079461) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271))))) (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 59930564976683) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))))) (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662989)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361578709332567638062) (leaf 132507192090855)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 62129856913489) (leaf 62129856716849)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399)))))) (.fork (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660084791))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440164409) (.fork (leaf 66528305946681) (leaf 70926621024345)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926621024313) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 69827377979507))))) (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)))) (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889525345))) (.fork (.fork (leaf 70926621089889) (leaf 116061638510497148122693696)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3326217)) (.fork (leaf 3408145) (leaf 3440913))))) (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3358995) (leaf 3490067))) (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231)))) (.fork (.fork (.fork (leaf 3408153) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3244315))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3440927) (leaf 3522847))) (.fork (.fork (leaf 3359011) (leaf 3391779)) (.fork (leaf 3211559) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))))) (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3211601) (leaf 3244369)))) (.fork (.fork (.fork (leaf 3342673) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3424599)) (.fork (leaf 3539287) (leaf 3178841))))) (.fork (.fork (.fork (.fork (leaf 3359067) (leaf 3539291)) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3506533) (leaf 3539301)) (.fork (leaf 3408231) (.fork (leaf 3424615) (leaf 3457383)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3441003) (leaf 3457387))) (.fork (.fork (leaf 3539307) (leaf 3162479)) (.fork (leaf 3244399) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249)))))) (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 3178881))) (.fork (.fork (leaf 3342721) (leaf 67)) (.fork (leaf 195) (leaf 12080701492)))) (.fork (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 16107233392) (leaf 17046757502)) (.fork (leaf 12080734260) (leaf 12885426187))))) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 83572547584016) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 136349106503696) (leaf 92369177608216)))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 131951596797976))) (.fork (.fork (leaf 105563719991326) (leaf 123155906297886)) (.fork (leaf 136350046027806) (.fork (leaf 98967321215016) (leaf 105564391079976)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 105564793733166) (leaf 123156980039726)) (.fork (leaf 105565196386356) (leaf 116560312827956)))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616)))))) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 14227767375) (leaf 123159530176596)) (.fork (leaf 131955623329876) (leaf 139652204838996)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376))) (.fork (.fork (leaf 136354743648356) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [5, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 24, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 50] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 51, 53] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 43, 27] (by decide)),⟨(m.upC 59 0 [57, 43, 27] (by decide)),(m.upC 59 0 [63, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 1 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 16 1 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 2 (by decide))⟩,⟨(m.bitC 42 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 5 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 49 4 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 50 1 (by decide)),⟨(m.bitC 50 2 (by decide)),(m.bitC 50 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 2 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 52 5 (by decide)),(m.bitC 54 0 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.bitC 63 0 (by decide))⟩⟩,⟨⟨(m.bitC 63 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,81366276542477,151735020720142,81369497767951,151742536912912,362875617185809,433244361363474,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,332092513292315,340888606314524,464033908625437,340889143185438,464034445496351,393666775060512,464035519238177,94567933251618,112160119296035,367281180872740,376077273894949,376077810765862,499223113076775,393671070552104,499224186818601,23356280874,57720213548,62015180845,53959954478,62015639599,57718050864,62013018161,195732667797555,230917039886388,160547220000821,195734815412278,230919187501111,178140479787064,230921334984761,230917037920314,459649822396475,477242008440892,442056560644158,477244156055615,512430675628096,477242006474817,512426378563650,398961164933269543421546564,58794086469,63089053766,55033827399,63089512520,63086891081,34536232497912903700555,178141555494988,204529834561613,239714206650446,459650896138319,486040249208912,521224621297745,486039175204946,521223547293779,450852653797460,521227842523221,486039173369942,521223545458775,21745864793,25503961179,29798928477,32174977212080062009438,208931102888031,195736424386656,208930563919969,477245766996066,490440443531363,543217001664612,477245765029989,490439906529382,472846644777063,543218612277352,490439904563305,543216462696554,204533591281771,208931637792876,490441517404269,486042933760110,486042931925103,490440978436208,481642737930353,34536448719079703908466,244119770468467,230925091967092,512434434576501,525629111111798,543221297156215,512434432610424,525628574109817,543222907768954,525628572143739,239722258862204,525630184984701,521231601340542,552018464051327,521231599505536,525629647851649,552019000922242,525629646016643,516831405510788,552017925083269,31947657350,33021399175,31410196616,31409672329,31408623754,33021464715,31947067532,31946543245,31945494670,33020809359,33020285072,33019236497,26577834130,26576785555,22281818260,3664450022650534889795930886293,66311590038,67385331863,65774129304,65773605017,65772556442,67385397403,66311000220,66310475933,66309427358,67384742047,67384217760,67383169185,60941766818,60940718243,56645750948,302267762492004626020765861,274910391472294,266113224183975,266113223659688,266113222611113,274909317206186,274909316681899,274909315633324,257312835670189,257312834621614,257308539654319,556419732115632,547622564827313,547622564303026,547622563254451,556418657849524,556418657325237,556418656276662,538822176313527,538822175264952,538817880297657,279308438048954,266113761120443,266113760596156,266113759547581,279307900653758,279307900129471,279307899080896,261707123101889,560817778692290,547623101763779,547623101239492,547623100190917,560817241297094,560817240772807,560817239724232,543220758712521,543216463745226,279309511921867,274910928015564,274910927491277,279308974526670,279308974002383,560818852565200,556420268658897,556420268134610,556420267086035,560818315170004,560818314645717,560818313597142,552017925607639,552013630640344,3723878398533908715133967536346,295012731564574974149791964,309522645737434884140306653,295005647204103767823323360,3367337155829698736959615799521,1851340786573205404646491160354512563736802,311907879299243541086212324,23909610725211147210981,2416152807,6174249192,10469216489,36780085483,38390698221,40538181871,44833149169,7248122099,37853958389,38390829303,41612054777,45907022075,120960507810044,129756600832253,116561923903742,116561923379455,120959970414848,120959969890561,402469848453378,411265941475587,398071264547076,398071264022789,411266478346502,402469311058183,402469310533896,411265404080393,411265403556106,391704363136410020340699403,391706724319651455163306252,31289353326164871090445,33650536567599693697294,394124871286943072905269519,33945864629959086248208,191337842970897,200133935993106,186939257491731,472847183614228,481643276636437,468448598135062,481643813507351,472846644646168,481642737668377,226526510551322,235322603573531,222127925072156,508035851194653,516831944216862,503637265715487,516831405248801,2525699939344351588937154498850,101210296612,3050428136091370625695794991397,2476177510334501902959153615142,37635807919851809476904,257527913381994995692802346,2079965361398734984301899256108,111947714861,110876397870,20203726429766389912307142815322420,295012141304800008190693685,114094936374,4209126706414113260082641113399,461828554846755158853521721,473913975381508598435877178,2476177510334555939557612818747,494455678061052546466844989,2416735834053376898483818205502,295012731600610359648588096,2476152119350389026202514690369,2476152119350389026210031046978,2476177510334592010144664064323,113021456708,116241895749,102822875462,696982703006230876627884922821027457634634,3060342537476944929574579081547,303476392731339920553677132,301056917940763964056211790,24989077512599129068293972283920719,2060145021258005580073207730512,85080409585215455019622469322819801431,291385511383846930658562393,20771653705709708026163038458679644,295010370147117758516138334,85080409585223917500413821525277938015,278084965896596592349352289,31288614639056880046435,3268312835528038054057002471781,291386101679666085457367399,102823137641,2416750342639168027681126224236,102286266733,113023684974,110874038639,297423793991242605182685553,308311653576219430940381555,28042366043830084112757,229723062631056051436032374,478750269027835068952154489,3723878398533872666537954611578,102285480316,3819501137640591742,3070237586602510439716137668991,112486027648,101211738497,3773396000105323967912179667330,37783490022612003590533,295004909280271238586569096,301050571450086497807700361,308304126367774272855937418,2525627403204806843238224007563,113022505356,27747218134252147839374,2535609513438380717716632736143,37783417958417406103953,3783299521305122794240196153746,470287788290532664729211286,105505984919,20771653705709708188292620749050266,470277161668759962972721563,67797605706495997883648211980384342431,309522645683378482124132768,2535602259293131225968621687201,302266286590364541470970275,2416744297419774144189433156007,309522645683402684265075112,83086648552810605844948581005076337066,27009186215327559356843,302266581756288517379789228,105505788333,3723877189608053071708579172783,309521760077484981921518000,461828407236833154376339891,3763492480381354750471275680182,309522645521242297663721915,10304702164991478401066422056653244,111948763581,301056475002715806500065728,309522645683343297752043969,309522645665370692764242372,2535602259293131206185198064069,10304702166201142054406405964435913,37783526058004213338572,102286004686,37192671763905632932304,111950074321,4129922732009881355041239863762,102284038611,25151356591633120091278263918105045,2535592586410618522293267632598,309522645737421677652578777,2535602259293131203978389131738,284130628156466261864092123,3525797111177821447951515521500,37634727005355653272029,9817300338970708342938067867996640,295012731672674566863458785,3723878399419406515654096589282,308303240906033340366393828,2535609513438380739706865816037,101211345382,2218609806404935159401411449321,302259054529800367040696812,2535609513438380752900200042990,297430878405763610013012463,3050428136091370625695795515888,2535609513438380695726400180722,2535609513438380695724521132531,2436495720376259463441191571956,36749283289814641971704,302259202175839138057359866,309522645611292299977789948,308303240906033336071000573,2535609513438380711117683921406,309522645683349892941976063]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4640952158988942539491148679182055501849850644155871340855945499498898539453544191164806122177677990059582974928203713156159160049566956549931567133499645305750649847844044396985936594262861207307726215582887580383014775593981130205856751952818029668581128413284496143460247019033992164097372380036514099602207372390096909980050143826403054373847758699942904055489360099450673124412302011439047886159044713102192306106834338148557028154000525023496525159389994092704652989216162400010402591932263363168684369127223790559095585538144287652038472433071560161272014250177273848230592315148158668827808438305066873006085297898727425299800216335900160598577486352808670157932739168349638007641551916291896516606135214664878191775602600452591532038765394376802589951360215448364993110480141022615344053967929021644276633862984330934116564270509025127789764803566607512236038839319148215503901139388149518899836593730093193780435858322360231622541139922662558396883967998726333918979675647201139736431547115509653343688822851120278215438918820919527347906006196377066636278852706823713694189013798244290099185991611820166568862179758463271930238370480010799761797455626480365798844021000944080083355166549774447856388727022834325431072319653507154627975650564762342425127114708885198181636728948319717035197270023479038953413255908818324260491288680774229273932533235687343322756137057811184982663904814112335856984402104365774298253129369475935024981699702319921404800130144628643679191207221888484770175661333271010792151519323533594938966532208199819017198359595231155356278596493749368557045563601807810631150767912732486568925205158724346114277640138916622679754644477070041726994895213171038661676353325918578498701462612181761319646238083395893308847990336267114529570729286079798189732514925624681156588249730378165392127882519400947044643521779855473661720976203521117071241796335934385045075394780005858778469658912596289821312125345114684703342144176451488184850992403410386853428390716213484334811786243050424927796823086224929884934184631061010360444254508219864550345672658477614412060661854034085965832850210348442459869595125217811477289238306671535187906493916981482190592626311427397830038588036436386092555061380480027192670828067616336751820974163896363874361374254137666203470093051117431199935191962347238808300332825424841979441291004798130239485152813392881082527075584906890797010459828133957793438483498660704175617651734676206873155162649381318928616585821331838693948227254251723247292840102025773365121040106429491281778736969079631720345388852190869523681418879733567010016505369912136112251954263257854777445617242870027715591371427412050260792354368134140773374780508124899929875818356013708600509756972477671837840632920187289623346203719465365827202096980510190143451640252939365323803891914873911052498859342647339193528974930999255876314205637971278371641257621384518283739957926921253918055730219724553291766014253501072935391675169039822147256400213856333463329730247859373521080554081672377817475770957478921337182212534188781783271808852622683042220136356141928422147932788010195008703347314280580481273514294889193490596777054203554845919530008039034155444725108285154985980214908685552917805208158984771852536890850722614023309679476287388196982135539471166754047526811717859854758313754885797685831878137392193250303803754157346773545655931324081660338905811131711381864537882057013447299910831738258277029814658711285867793262422509177102415536191744688173709407434309297455844186288693796340764144927932971150331197220473353717472269948535006550391776394330470935241911027325386663235345698503787686014542393545393989162440566380744703796101245624083972255687969349073249943163412458480414990117164975331814100645628313767584213196205355588067405907561294355522794829841065817577245117505239124591346205328492139510977961437965462639738880439183576150077276972237342810964263524342761159268749196231162816056468054108385987487292145398284149247087532810341450234169749947271461405133716158034518645184645745221093426696559204050532934849338520028681065261410968099392308040962188998054349675881342491781320957682207562748558963279007738321469589586002661113701467204976208832396082190140416385835023996624393495238818732470998646606568970977861655667513193231604860277553630250850492325834113784264184549486063570313059069582497758475921664070367810401471081786755535219053717094402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521760131528172617110017,295011697718145550341771778,3763492480381408740881655828995,309522645611314291016176133,3733781915305984538622387294726,5397422868257550026249611619783533401472406034,29856974740725743986936139547644435,696982703330798953933988280747377105998360,301058836456188620449813020,24989077542822864908519858592584221,70456386216624323759461067773664432673,23041728506159402222755218484400674,111946928675,372358007887384040822149669,115170382375,297423351269384840449135146,3050356800613450082208637424175,30992789678531565930422283925426736,30992789678531565876414272769593906,116242420277,1938453072505124126963317885601132298506807,479948568225676996370371131,297423793991242607867564608,479958604479581744309408322,70457359891139638563532955323616924230,115168023111,116242682440,3773381483992360453135567295049,3060338910847023991884305273418,2832560357779561272978568680014,1938453072505124126963317885607733932200527,302259497341767518455140947,3783299521304960605267365433941,114097164886,3733780710070000138491606798935,115168154200,4129908222390964493305439720027,1257898213499594034883698889310,227305210955793596409877088,3723877189608053071699988222561,27585315141253940271372237661835875,276871759909884336914338406,3723878398533908688737902826090,3763492480676610742045980365420,3060299007143878265344639767150,3783299521305122741453168022131,102283252340,3773352469772257303686535320181,2436495720376259463445486867062,115169989239,4248750463800889492696113746552,3773381488715303467134850044537,696981374102783336583550534367036677165690,5174208487369903609687018976162391751464751743,301050571432061101766021760,3763492480381408725488492253826,111947453059,309521760167611944681116293,3763492480381408776077034001030,36749337333016075899529,257527470516024240295744138,2476177510334501825987165655691,114094019212,110873252493,302259497341767517918794382,305885979634683029876970129,28558900526089675536221329599468178,241814238730091270764696211,109799772820,276871759963934130317857429,2268127411667032521142139196055,461828554846790343225610904,2416716485041508486718147039897,249922448552422044946299815446302036637,309522350535497504375313054,305886274800611405442912927,372366714822651027402134176,116241765025,295005647150034184015811234,5397335743342004957008384139956039195459457699,36749283289818937463462,23041728506159402222755220095013543,309522350535497500080345768,163514598081719703039442622885966910123,305893801864919384413311661,34831632655246777520815,1328621887211119427156409920999575716369075,3050424501049698372594478256821,111949288118,3733767407458171298338078069435,285340734711801393967174333,189424401348636873194902144500269454022,691534197289090745499707799550777822417612,680645824944624516937202231289189549871829,3733733552221550857218802979543,489630011036498777707057882,3723878399124258614864468775645,32470161148251430589151,454574999821002989960434401,29856974723800339718409370964759266,3783299521304906568672933286627,696981374102783361978372380764608531010277,116241961702,114096771824,28337117550869238256370,302267467254038449236808436,295011108088938300936131317,29856974733472189105270564448539382,85080409535713575534448343484636205815,20284846164662158320711406885868282,166172485690399667443894345174160052989,15578703124155107335238112896848639,3773371812585659403318149387013,23909772878986988360454,32321614270791040504584,232139437269527187454071562,15416493386690639906371913330037518,297431911243254763545629455,2436488466673677744489534001936,34240472037204135482130,3793203037191682791817545257749,3773395996563116707419159270166,3763492480676610709047746138903,301058836672403184003355416,32026394321216353145626,470287197922664710911759132,459410703171527897864082206,295012731564574974148907810,3723878398533872701722326569763,10304702164986902995967419068748581,680637185043761743939122031412482794525478,3773395998924588214418801169193,374785156793719442012574507,2466254643221995685269370573612,28558900523671824005096054224491309,2515764992124333326563903804207,2515784337298990690040006316848,2515783127635229254868411618097,2377133843235266664079709705010,308312538371322039957984051,278084522940520851268703028,2218658173032152683010557219637,2387030109256474025168583267126,2466258271770738362762127217463,2515764992124405432545580159800,170161387157173928150219507070226404153,2278072040624667082946726859578,170161387157173929478240947597052220219,2387030107042468368978693591870,2466254643222374073399976661824,30108185147923100734273,32173968282603196322626,33945143970446965805891,34535439789602838221636,31583672463447323906885,30108185147923906335559,309522645737445879256585032,36750039967126250623817,31436639013189729227594,406215605132538870822867787,340930363831959589640278860,442483380261475680100225869,442485446314837330269508430,336094070185619924984599375,336094070185633119124132688,319167042423477278177629009,319167042423459685991584594,355439244338615427194229587,423142632894712303955415892,20203726411630141056451534640911190,272040779628476411782599511,253902021312832249476518744,406215605402765844656952153,406213243949297436000260954,454574999821002981101966171,308303240906033340366492508,279289906697023172663087965,1257898213499540007081870234462,1198400920284492276967687263071,1257898213499503969488221246304,3723878398533908715125376586593,3763492480381408787059264885602,3763491271455481050856539722595,35049271596843900279592537636475748,84415795567524424396280674722102874981,67796956609947007405797159546214552422,10385831787687244639828752843969389,493256788495342665231176558,493257378863210619048629103,4278463442890525758129441543024,4278468278593876283036271448945,4120007120223468589941995541362,4159626037183951283645597422451,4278468280955347790035913347956,4090253029095270880087980479350,4090272371908672979719595070328,4090301392622498481251604566906,4090301396164705704361229620092,4209138803052015969734732485502,4209143638755366494641562391424,115167761281,4248709354123799555275068380035,4129886453165805148516367045509,113023030150,4169464264581917168233097630600,4169524719433412293938318611338,4169524721794883800937960510348,104433423245,475112864947218479671546767,475123491568991181428036497,106578023314,106579530643,484794307758040261008233365,109799248790,109798790039,282920816586847326348252056,282920816586847324200768409,282920816586847320442672026,282920816586847328495735707,282920816586847322590155676,282920816586847330643219357,2317687329479453352420422849439,34536232493511633540000,30255578934535570723745,34682797512225863111586,28337333750042583896997,28337045488880106607528,28337333719256258319275,37783417951811477476269,32470161148247404024751,20284796639806441709977091107197875,2505885652097600298778958631860,2416677798529620899475105158070,305893801810869576514278328,291385954105665107338073017,2416750342639167902335458448318,2476177510334501916163226276799,285340734711818994744169408,2099778444294981667034041947074,308303093296032159240262598,2436534410725430145565474788295,3819512132756706249,2416735833167861145145346495434,2416739461273719756116578145231,3733781919733761615448401384400,2387034944959824541287104648146,2317670402747001198388252251091,20447046011897116604632826269275093,308312981777792936201655254,167502525477800362327216208234809529305,302267467019820483630142427,302267467019816075650634717,2416735833167915194939288753118,3723878398533872701730917553119,279812878904908069674180437794372588514,2416739461273719753907621893093,27156778182317086839783,295012141268764605508916200,2436525944407211570107343934441,264782796933714012697236459,308303831273901288814613484,34978161647371867460589,2416739461273719729718365950958,11151717557364347468139342801340338598374806512,2436488466673677744489534297073,2466254644403037751711425893363,282914765478284221047968756,411048357058066173695497206,166173297343346817027320409715485774839,160190797717480926928280161294508758011,297428516934256593191146493,585824733805084407686548113574469049472003273669019360091288769535]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3507700404689245787364747231432056113986147099457911655772788713497469805652066605206636497973863641515977079122951728353609888516669241633511012210154913070025801044253105063838109149901166298510695781067997588391006924533236871091451218775427552468144364787983228325539041249229923656154036822857854478838244984121219327574637663236721871264756507725778952113422287853621214698768595841013910852838620386108323558896668821990503769816281213266798418069044552035911234358534013359899608444183128198304419436068659308328356544731484140808449384669463231560755678420943924641418984066653487697955043499181645231632265030001719185626705158100406026609088238943051278828463970571400570061642662432795019206429151384255444137845729395845669651786932708772446941643990605079053719280817560025074392470838376239159392449321733662698564634259260762971266173342925099032765204010710208773897773992661314207725077784087455245907502518187247854849937178743575138972908668257767811275436182752982963071848744529456705388869814186125161047772341322484479282667007282136410439576037053830137173067823329618107915834761068744009275600070518779373615041806745468485728842028581694681748153998986825281362588400704862888515583994000550731460820975960571216719609858969426626759168049811117062320551383545456092928344185189435340489393412387520851745763686364862297099080073819368040801752663815940195946301979453883110765353446787100508485325123822002577226618518232630189658494499017190317104737305042150781854223017967578631137066988548361525982730263976211707011970281525126850887238361076296456998872980757505895246451686482232657904188846415170993517533888741098579116614327648491239009115419369806012637686874218870626702784250436911103740541120297163808845459173473511183909583319709489973024517138046226266244641129204426322523140262177691001545035401274012705879904387291141863459274033480527616413211280589357040639475808571271288740552761514675628033115338572336812300044565460331749191583272970862592994773511004277756093254394401924194627774165945397948859381152935833238980360685534078623179828858339802151249621154995795151638917081546781175425572856880124743601728323502421132816360696195563132924296745193945371533006225665383417674673915723001791164245621051952893496008097961765082445006976311904071383736705306106014778814418412605095102601847134977710920456180606963631511094792595653409717816225978283392736353536536688129259608201995096275362077372486947317765135596142958094102206812351651974905118053701961149301608970746929269631567050196265660520677533321817454788536063507893869386304362722040437337830793075184220700756079464504088228027902509675001216014359916540118506316823832860569026200209072646398089225246998095959872142374187612216718976141138867089491389986389563881127307399289314464223937168208096739220742323432270352749993382890713170532407105940571444376605749566776922099596496551853156018977542481726396722970314265199611847708192372310826015925423506128398413731588449174899250455702691737707319776582914732519266870298866614268888117097884722898188108061221922202407444948876875262636867057826981329661597705071992455652859323497913800730693644939087602136492882212636124366763933765036395406331851406579120604460322383378603538320666308271365262716234213159075333955275057830622379990821902601080673117174008982916611682912117106265748780587683258285016453693922465160161423008817618423920405033543861202642176978483716907567514058621990335453030060853135616608043483346998318324074618757242945300184133691043187742694803494782464493300521157908973900245600972947710384756555024688657307424409070646489694902347820331642304414301964320977260305549956639241416680151092885703178428257426466538585025094777671370958873909101825350212576908309133946491876713461311727907939755412187143384755697805058365265405274165668172686712917735361109664771016929974011164611059183918778730626362742932597809844846519230745328412312871032947841578463955132668975414806697451195662)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10385831803403871311258012858881037,225978171401102459143189713112776971278,277154422952952319775224271699651990546,373576969906822835255120915,37191878778482661954581,91546620956,3367337156862788462685952021533,279811905220486822755186768686405522463,3763492480676610673863373526049,277153449228916991009379161167478527013,2387020430027524740010880537641,10304702164988673919436088834692139,2416745504574418062178744144940,2416730997464582686614689027117,304682365432396758633714734,3842681951956134581177951196207,203121971115918910366684210,279289906678997778227237942,299846662153940440689710136,2218658173474874540779586458681,28337567983399742739515,1901697160333869913147228951617,23041728506159402222755218484008002,17769470778161000238398614088029252,3921925832277013384419533460550,32173968282603196486727,80427868072397680304756257846635304011,5174273840196140618334971227265175119138001996,82955899981,61149356139072222536005628373580256335,277153449228916991009307096971806905427,34535493832798366831700,286549955535177423356171354,37783490024808610927708,10304672454427731070294098092790877,80426732138609165279380033112810230884,658865095573719212305854200108931993080936,309522350535433726526887017,305890702469599640033039466,95841588331,3060328028448395935792596391020,37783526057994817868910,2292346735076584550212145894468149568476272,3050424501049698372588841571442,2268127411667122595333709862003,22717170333585195676965467746669684,1125473186273193690495435806302118689965776031868654723,2069121502376488532258625379062502541661319,2307797108824925572868450817161,4107742508908418186,2436553755900015493231129433227,295011108088942715088802959,85080896432399607344587011642351162513,2218658173031756291474678879380,1393956766192847460917691109681748976342165,45677323562231731524274072920384882694458347558038,2228535091960079097015898346649,158193710270861040181265948287959045276,2238416850724183394544560215197,696982703249649489134464017534816590238878,37045314008291889779872,28337495925805704811682,1339506268788147101443603272236979265868964,2297896001934901052658784933032,256320609110236663533704361,295012731672674566862410922,2228558065830944903022669632684,2535592584787124932802786137261,32911838036754411623599,2436538037945628872629344212144,2416724951802412882353000191153,3367337155829644656380692010162,696981374102783328122250460749541778822329,295010370201160965587342522,696981374102783328121069797064632454517948,85080409585200949090504828480282989765,19554590255808859397610801856681159,1388516896887678726222996641882120607732939,1312271051200812583571164243902809201710284,1350403942564537833399225782042702287705293,276876482852898336196400334,164178806342241250217923298087833441488,15578742729772703643040896451089620,298634195694498312483771608,2436495720228595419067758449881,277154422952952319775224271699652515038,1361274370087642351887255617601463289648355,1344952781555640321785227748073507641103590,1339506269842911637459223167849955852293351,3377240671421038765167847544040,18661936420845493193325855960470763,297428959638095568348845292,309522645611320887280112877,302259202175839141010314480,20447154954256206821151155791467763,2535592586705766480249178592500,295010370201167567220511989,19797899952564673418709661704131831,276876482834883922386097402,10527198655919913101539439535556332710306780413,28042438110221288936703,1361289658887129440048280389664088835233027,31879811277092125316357,696981373615926269470915442552304879703305,10142403264407387126731452154549514,1285060426603059688532029074533869735122187,33208084954392925541645,3763492480381156550297638573326,10385811996363685016678019982038288,85080734113695610434880810926968804627,85080734133492979066594167933251491097,58490900147502390790198005455315539226,2416720116099134423836301366555,285340734711810198651147548,259947093583189105867265310,2436561009897618968197820126496,276876482852898333780481313,309518217906306064357266723,30992789678531565876414268742538532,29856974740725743986936139279144229,502932032605588156948682023,10348711026563363692348696702363771761456059690,35421784130496021435692,301058541308287839143499054,2535573241236033231802486789423,309522350427382521721099568,229723062631075845329589554,2297877871589705892966401479990,170161711735163218228666941607145116984,3892234614885201898028365321530,4143813095423579451,85080734143402544010713867017989526848,461828407020607583086941505,273244834714925284021343554,3763492480676610735434146157891,3050424501049698372593137063237,31289353326164872172870,4050661917871631396599383659848,3050424501049698372587767829833,18243686561005654557808087485114705637470836046,3423140386208716114,309521759915285021760066900,23041728536384761700718761183352149,305892768649057679571948887,305892768721132865795921241,3763488853161210035830299432283,257529537037775644066321757,85080571794990405781694210867874370914,2278081712621519810338830161251,2466267943767591090154230519141,309521759573011450078991718,455773889440793453876876647,31288920883831541241193,4129890079943263992403891164522,2535609513438380730910772794731,658865096222845462188230499495441822291308,696982703330798934589699265315005591983469,32617663014660034663790,2535592586410672580881959851375,35273309543754053522800,67798741600669224645452894423341995378,274454203490631046900323700,303470489268775985860318582,309522350535433719815771511,24339485792427016597706669793252729,295012141268764580006499706,2227012519653604516969650643044061765899643,80808416636,2822654423304230979103673423229,85080734054267234995057582657896977790,30506011840789780536712614946051455,2456300343153096226788343453060,85080409446566169586263853060223276423,295009779797257610433041801,24989127097901136677734560738088330,301058836456188616423282059,3773352469772257303688146195852,19797493857452180447155474391045520,37634781048553328579985,631635859755516942799583184777927449515412,24339961197672090435516342991754645,36749337333015270102422,309522350535497504375313815,170161711735163212030488837863302501786,309522350427382521722148251,1901671769201714720458137408925,308303093296051953671116190,2416735833167915194939288622495,20528215254729396253992505972135328,2535609513438380717724418381217,297423351251352848142472610,93547479525076172403227897398994100790558969566631,309521760131583148199024042,3050406367162404153156858975659,3050387024349290319090063021484,20771713134087214659384079620969904,3050387024349290319090063152562,37635789863667294770614,34536394557122156008887,3367345621852282959114673984952,36306507388855183971770,1393962083753946968701547770598058430043581,2416724952687964710671736804798,166173459731331928607828339608989144515,2436557382677474330519436203460,1938474340153056681988588876679491552417222,1546370692859918862853756888927043240728007,2535592584787088910602568504779,297423794045288006176937420,2476149696628070683185024570830,302264220284781517201020368,238184952586128548187149777,2099763938661282206735015777747,305893211515041631793321429,170161387157165462127401047161573479898,34979170576848733148635,2535607094700991528149591102940,2476144861367676229619079419357,31288416254140858668510,307102579966384845933778401,2466258269556732706572237542883,2436525943521749829172438275556,302267762492004611255801317,35049241881443712377145271124760038,493671858133208324219337674613453370904007656660679965088390714859,2228552016921805903403476588013,256318840042486368486102510,295005647204103770776638959,295010370201167567222085104,17688162846152130068757161623688690,74445774203715786664649797383481398772,257528356446190115056555509,3723878398533872664338930374135,34805427028982903952681496392340984,67797524626382444011397843746247808506,3367337155682124784364033807868,21418937649326357709934685665236477,264782501767774641477981694,20528185553838826727895835537839615]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 109409626259935229084004124616303839219819751087380056924563650214548708010573350401064721382535181075542719065219540355212281222808100233815418658609318148120480887064925224303267720387196875966531666662200572867766205462960398956088734574104359087612465138131907948195283259469439240295838914867789046919177317960236738048127294734954226550433731573061331233772139059454767960169321692369419107936769212792389439125879190360755330170169731564873477552338697984472209937319554482324207027028276926527499562951559414856484831986607141396948326069625650043856342990705238275491571237001942664874164451356782085666757154857978827696961496137747512029310540518863960719279153714093211772710487283867057905028381982378431426206738134077947932751450571761958361467482916621271121106696947634259916036101799499346484290402767941780009294832130676637146875748095898841793985245622102334619397851239740142939226757577421507164639288518222395293332187206298696767356998427805135692953986667975462989820697686072444527963455816079803023017087811905758668170632327898615908344425280444492419864982452649981257060406714075963226397267550325184190031616136360303695740970817032940981843923197102348179296209417213947529545197651855986036494756854747245274310441039903009515074828433230845596702178363768857912570001544812503180630284720389067724852565169643549807603962722113460584259608061274910517932561033819431402376736037689375920422174359681632202656432913025079697741261442836992718551104080647465079108122374361357729537231702481085456121922943304707164419364562594746722292993598040704149461284161714675372951129256629330749055315787026578503762216677574501107526326829753281677357614857338793264800256610149296866335462983632181698895262661529238449461104713694290647208129389316846221459239322641966092989239740451360541768612072199689932500015877978642558224993023220759520741391156256313915739508299786154375724652993829644707277276519482101398150917040280198376787235359841623392595055419734605854628882133918841176700702901159811751973031030787348030492873236400462774169105690788559310219507509797172170070307766603226477540521742850506748610927681508280816855302506498040595110727823013530238600781332620001148843418584518269001706266139774487609694982143597209480630283450943948769297565012425700405566544312577581226993203733214056386951419936136099475106440604351243041347324882847910339749571947065496124437446981274296298374271922540344020021739545780452036067745105637800895784935522871405497423766212192358195880986854581574185801652639072020542466398867632774306194306989608472459926521817538887173091926479387510986330132076486182109089720122157552807303901933842737863641942616386120575449357706443953785397502202058110947231402105431626215047827735022145074588900681015450397473568601570544837978240721596330719910061557135575033275312450218005431286298435164253824616639786754881376382739762248326244349290345318777800180941329091559932830588076543079343713489546724436929477198239351550059633963848947768113176993148660862174997637556175179334656395382273159434277535625395491456315895529029475965659686151721195610921430035592452939409109728540104795865379881403466359253594892214128366533764074427846631497554641829539971438329930592044831068606182112909488050964796356322178665983159320695681983225811320074040779856996605679964312420172366626140374629573214971876653807825247010114710621915795325563795470718652068035479752655899049456332095367361611624796634160302214390204327733758803008494062258749366765245085976048360456067501559881810684508074536545563388005413247456227232216932892231306147835289072129554028053580124075657785778538699411349337061099424412345969040004132713248808073221623824015310328443133475985674634504935942196850349915794409083993976938968575695577385058991109387642921828940)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2505882025615091126907235735040,17931749874120247487606912100472324,2436545286334863663240038782469,34978125583382422361606,27585225986602111447124855753577992,162184964348604985494857252019271505417,33507511276721658901699567054591498,205376111180557190199366586613709805075,2525695103493445145635467236884,33832128924828120125821589575046677,33832327020619486815331351280915992,33060384707474399073818,2535609513438380711118757664283,1355847134777367443422545915224913008924188,19797899940475415060339222150616609,243021246520722781740602919,4090301392622498481252409873960,30506011840789780536712614140745257,34481304688683962324103680413308458,3208861485036234814373688153645,10385831803404314033131170755810874,279812878904870586479869875017007011420,3723878398533818590357076350563,3723878398533872664346716018283,205375867702510262222590531748359706226,92085665628290557758619905638700840728188813219443,85080734133465167279417053318921098874,273244834714931881091110523,20284826335851861729320266833139324,37634654943364911502973,924931777783629687219590047155542843048823326352021137,307095494705136548119058066,27585225980556892053241351174395539,3050430544645670673623737472661,32616690140372225660567,5709682301696517132684382637595283649372755613,37192960029470452225695,32174977212080062174880,30698553024673011177122,3050406367162404153155515979427,83084944741267384262372136243547477673,308303831273912289031689899,304682366567314857698268949,290177470341320526220236604,309522350157142350796527464,11062509097488693951017125307846814380531062635,33945143977044304173024,170161873984468820345710939664747960311,766340952269140855502245104652840277408491851257649151]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5023693425097702644563893837588232110488406227367640507598002120032515668489636853452068253120498099746512463647433979660904326769525741314826907160011454490635048439312197017344478544830589024724847182785998559728268035751027402831592449522518145903192997874778564363244261109325371576700273245282045728985471453209998285916944133224064923226512566993881131495565528191919100640407994968320019354578200381002875827853187627525119924685611510589344663905316567873775217368575376846685653392232516649528791480941681110058909856574189593653889306300141827915353474983067593084821675185065791104314543762874946221327239399743048682791280937501790711379804213927833115163786069825075164226677531121945941457808674843010101245555742294233396792633593310484352202605830570663692788073717802014841481971078865911955483149178224336366243391475077638778411706437365128399158305202083744050164586831345493196434437796198247765901722742136897029739490995373439958170288744953621467119361714108978899599495234564964664949337347539731724863415048709545247056113489010829019532682517223339901524142090269767464255450977852186547972944918113650282208836525164535137428509683997395680314900171398073781426099859374214554938315045465381584497709788342612983291086018967847954112444304959692967921074836503179820639525509253776881146855882969634426771892417653901875261522479276977844720323718483291458083820391604181742848723085318196848074410306333911905714101752819753338287771034249644736657278366965043364947421257740056079471996653756171091357362071286464595666137729203478244294900148111875042100931296133229337963246087354849398213755580705277983467455569053321028907043270125268938191038655734371265857360185095306473855997308339308345304198478249082543301076515160015104031653418728549998138015744087648457019619343086325150004008831488629651867472754791942009998373089535323752595465100984915636564850946214155704336560613861136818050311998079252908511728024164651039648514381232958685419115108498116735022303967202083949523049988229030713965701500991946516364376889808771047711511224429251308893520395787085735662891684357804711784562876905246968077530318720003261322811047420341299674536489330574448728099313672560448546018209513970927685715027841912538373055417718296743800074435187378624883035174821831578503911539855480382147258106365582592835273798119600943435131437342706211983449919290357695524176617067755223084069692292385654931712159586432413392503599956756400931016409892606968256431857070655367959200668817753307253088318894582580000453626766689809827514317446154095528414500698496464761391878235442400080373807576833652694683628553812163924771021843329608078816364326744315810308930098035696416026568990547506690641826313231414941895788730694843137643953607945047147450749291989441225280031486134312184083519236377990414213668169043454308886517168040011414552673068545070350278843619195395875768019513744468411383527700552662788069243322784107672113756400636040753582213066670667803251312227122922599941825936861957908)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [170161873895341973368088050569901512736,304685908918776304995670061,4017553956854798422,11419370021325858296950643398697539360118446176,307104351286161486278301795,680645826161727554313344410589044968659046,232140766624200333775738983,4594082886394812520,3927605124642084969,37783417916627104864365,37783417958408547637358,309522349994931395518699631,2387032527107716926675613653106,37045295993893917235317,1901671767873459075158502283382,37634745028553745963127,19960278086147424687383575307229304,276876482798848542256011385,295004614078322860752017530,272039746358481350119561339,20041358196074371364461795717683324,297430878387744801109088381,276871021877967608932833406,459410555597586292834474111,170161711576644022269026399196173834371,372357417537512892522469508,291385954105702490733385863,2535609513881102575493447620744,309522645611327484350404745,259946208121428378947197069,279289021235282238562310286,291384329711228145885452433,264782796915679820830972050,454574999820965605759785107,411053227052551430178740374,1881896165367509754192568359063,2486073775323033812326495164568,164178806342241250217761168495342524569,2169124850849731419436969728154,2268179400643084937144448981147,1238086335987229865071686883484,170161387157184804940586969613832558749,2535609513437822187798076266654,3050430545678742395942117087391,162181394238419629127263435800323299488,132938378350957311183242123299696679075,4129922732009214690340228733092,2268167311384726566704895465637,3723878398533908750318340184231,10304702164991478743359784409110696,33832327020622881016240913838643369,10385792185693475230774514389129387,33832128924828120053757393903425708,1263270388984785606976159265425265105311917,20284846158609854566378692655388846,10385792168770284373316627180755120,10385792185695245956060604315506866,34156845569442210263649387090319539,25070296340730316931745904729921716,10385831803401509677656611004127413,10142205168611741242949953351456950,80427868161551126159978609706995718327,84415795567515960144007297550290393272,85080734143368688774363780433075673273,80427868112026271033429461185101338810,169496691514600756586147933799960254651,85080734004719403193737504735049455804,236630168396478300087043061359214991549,1017785366616355736772187849979763398216596598760806593,305890702577699229794441410,23041728506159402204740819974920387,1198451699891823006217954695366,305886274800611405442390216,276871612173769171545462985,276871612173775768615229642,2060175245436675725923904264395,19797493857452180447151076344535250,9317956058758073430759218042018397655946250032988809205977,11107099728096437515142092565397331026569599197,20527700224519485812100455857133790,2139417916241367092773257386208,2228535088418015971499210840290,2416735833167915199338140571875,11419359170842272013959659634659552577517000932,1393964742534457032954060013996527411271909,170161711725196827278437964958218066151,2505892904176598281485359749353,2535607094701207700931704887531,2535607095586705494857716996332,308312981777799533271423213,309521759915375181981063406,696982703574088819461061451322748981090543,2268180609716298340578940164336,309521759915322405422930161,430393531643407235837729011,19797890041790804217986280237177078,2476177510334213606610425714936,34536502762275232356601,290170534041230236980910332,372367009952535204732901633,1938418523693103515270380496212275793893639,307102431815925334666123530,1328615239042711351141929650579851876243725,2535607095586795531661597350158,308311653576219420471171345,309522645611314299606604050,37340209683300512241951,37783489987422799665442,2535609513438380704520614156579,285340734711847580704872740,36602663981590121453862,3763488851832612035582506211624,61151628056158386069895997406646704425,64474454409112587928727811650118031659,309522645611292308568742188,696981374102545613409348063619647491840302,309522350535486500937537840,232140322929415510847559985,2535592586705766480247299545395,150218342226820857967099706199779580212,165508034357877941549763662685065451829,3367308141019678070733075487032,631635859755516942799583328910709858900281,37634727007558166059322,299841940706251253621758268,163512407106055497606972960848680130877,308312981777786339131889982,2307781386147956292213910673728,291385954105731089848113475,23041411559657060924858603296430404,170161387176995472346557823917351770439,309521760077484977357625672,2535609513438380717723344640329,2535592584787088904016773519690,170161387157173929478655296354956351820,165507790582669788243555286333932968269,473913974660849086315436366,165508845664166816709109368794273290576,225993748123297664182642430146966755665,85080896283817784868445319669868370259,2535609513438434796092506741077,61151384419650298246720488980674386271,151133585647605209121986912,309521760077504764539869538,309522350535468914121021796,3763488853161210035821708482917,279812878904908069673603906664735578470,309522350535468915193944423,162184639830051325739460424228714715496,165507790830268679532511307703632533868,28558900518836120726630940724337006,10973219025011673613057445697631738572217096560,1393966072005812017716664023347488868931961,20771693310119853911418778222074235,461828554846766162560096637,3367314186239072009213235206526,17039707665120274088873382851348301961787218303,494463352555136346871110016,3486193907448908450652113344898,4090275999424091667344141687172,253902021709162212166834565,19797969280835569518415182232164742,85080409446566170472139975737039690126,3723878398533872686337485445520,3050387024349236269293706844562,11419370059878419647168037100044983215687997843,3525789855851890215112350800278,34683914569881133914519,3783299521305122741461758974361,295010370147117773816502683,9220067906450461886765838620179689699630909472691001104796,4120007120223468589942800849309,295012731672674566859299230,20365847024664745532887587247626657,2436495720228649482054496197026,1045415228786829455761797949068030960081315,1045415228137732917650324074786775141325220,3892315606715947087957032311205,3852701525458814919160260336038,4040868417629307667988055333287,3922026173857911161597739407784,3852701531657929866203388451241,3892315612915062035000160426410,4050771931744475763144120211883,3931929687973079256753804286380,32129238419872409224308235301198253,70157654437044745314441456207798624113733402827183,18243686611517535381830027159321738590411758000,31885849523972140216861078991051185,1045417887567339584087673761923824240171442,33183923709585428626567723789523379,18243686611517535748265115081422649414880795061,1045417888541014099398050326985730058033590,1045415228705749342203498732358870035995063,4044307957438538487271718864055841860886604652910387913690598044998072,8564166793420803048093654938728425091928103353,84415795567524424396280674721834375610,295009779797226828402891196,28558900526089675608294316799990206,8564177683784798918624673400602329491743906240,3723877189607782855722345994689,430406665797251917004544450,290170533230531735378205123,3525799527258447132141183703492,3367337155829698736953710188998,2208736510122649265711853345224,227304768017763045266856393,308303093241988962637879754,61151384419650298246720495578549459404,1388479678179248478311899987806571508799949,30505942512520507732433790361704911,308312980876996044913449424,8564041564191484886412073676820866642938567121,5082265909347024365172429729487232281520630113186123781334235967855076,5709682301696517112872505862614483629014391270,297423351251339651318585831,3723877189608089100496201882088,10304662521891426120983331533134313,2466273990020326920764349258218,8564177691761140488618896877114587521797528043,19960198792695831695346800077249004,2466271563903627561578576091629,32616690140372225726958,2416724952245188803124070226415,20771693327045110696104533168232945,4040782583748739252703300098547,10385792160306032874743317551553013,309522645683327902709422582,32210368003878269464707326762228216,23041778053986333115929757148322297,2535609513881012426525422098938,162184315222353895374032518914072779259,305894244460641159907744252,3549170796561996285,2129479336930903436314551294463]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21418158736424451645223605664038753212586788135343775753605612373766112640836905990549178630635409700961148478231328005767858292757512618746976645587497042571176352762309112489560916122451629989871048650625135839662881931354769485700164044968314977579870441506220153833877549385287400252970847160540423038891731516824278361693295214656322540596479974316681983527541659297906889509787483926805503546077164797787582800793641163667093427913634193125765115514862100566935294692833670422758424037808441518567795053674490477033697552358828481603741525253749265723600662855145828376402097501539297735062538020204871701423157931695275094433940195741535963639931540958233892911937561406789135259912686053897396326916472203068457905331287890162854279273867962362697111673559320780604174417893280973942336691420338205157090555685356143802469693769962232629843434060384507494736100583430900673994457550635460771197020265414150354550423960304669458215128795820012737393579218462283367372523045006605828072710532581236080593251573684844903742945281766859564023748934390455162853888371713927455888977168169384847027597944876391785376047857969142014822772602984118062526043599630934097407546081724160444966406726067342650626394031426029319344999080663541683544816399159696118394278851555872553732081320902794202111074624737086377238546703759986166775745748515153979306907996134932929521500786221543028948354546651556695006817520173042052644179364392496585343263900121716882546657475656358419932078506466285617859665512165359714730774131444564141886362276686932070490663108168300051935953603553056301950778678921142114181688318829140663641539863672380463647033049393604557041232247114870691683434000957909225450164017284591719157198360821619795501345796976233045188978693825384606423537952203999112277707498934457367414077104121841712354139525324610964595004791783939074128957867800421292241009385422410740139185334502157327710975020641635990913257686659521218448205746767314092895276231219450869709000060493732929059955080445248174148515147403968692370459146582425396643799345752255385121698649638151412319331056713820943231205934737865380207792635997796787691312899555009146478508589180638166154552262322922428011175145052349291693485310853286954403554445284822133920090210533471998809459319625251559148327272568657399522419803794933814048324830962182987269833508920095931130631450185685705455801960258991320925510590500747485511036411024533974795276402685666247375808479305470739538915752697458458449382814591149369904544400919571764077060736822894598140749171984559820153023716801417944111022990574231302132471886145949132710909945700873906532967586539886461084638821476053711863174022869160894779715512911516673703084495006803380426449370528167837902282955179477862176152200716051034692583151742781029313120546133128755237073641427936382529182528629975390172163749976313402709694922259093955549100802477002901812320891924978861963817760121835775291080612806926618053767670084595062834972616654028992275533764908675987739139740237921628652735721127435019073648975264847343176591355366979279879745577792366819507128037895225989696656445817023132880287033454226913254553620228882786414572293373534179752792001365146607123892373020321968646834443610943322395905227841836415539800242967389845878351911795411908749630628229424261020593938125074829547424970341250247736891350131377122448828200520824996213036344567692850270620386699521449494241324524934895185120950008073891986228511430966668998187490042212456059204754496587182088943401690962497881677337875283553497312240029676911213799098325193715314705586461350863335443972583883195924551992232264623079826555580327330242335048524194524345582498623292064040479377540325733147259043444072768398165845544269816222876017818887467239284890002179652781763344273273034916888)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1393966072005891250714438844252835603814913,18243686611516318437253807616320365604525775363,31879288760580645820933,309522350427382523064326666,61871822847584039994730934048174569593124309636803080646498829,37192960000856573123087,31436620943808122165781,8564166801397063637015568182740064318328609302,28558900509164714169720502517013027,17282514680680630446739420717521446,37635645818847963879979,85080734133499023252970383310095784493,156867484309427894726150206678531840558,3763492480381408787072150280751,17530454770452222522262677401504685756263602787,299840169602647393511414374,475120244689819433395427943,502931884887518183662230122,30830530399284500387288126004828782,156867727846897155285727877211539642991,85080734143368687593267697176254225014,30992789678531565876379096182626935,1901675397012191247867096078976,1339513580353677819544650990788494349048449,2436498138227898598116036319875,3723878399124258614872790276744,160191122354913103394714178018261080713,257528799204034895367740045,4708200486886075263484637953751858980217136806171339070098,3763492480381156550302202993302,257528356446190115055901335,302259054529800367040469661,297423793973223808626891423,297422760919513692418054817,1350403942564537838235371818403174439131811,5709671405350346154864106078855704401989474982,162183666145628870042725544627421125288,37783526016212301486763,2535602251323164881062425795244,2535592584787088897419703753389,19797810808792586675075819711535803,2535609512109836822241314642623,921962006456507968910149039603818748306626229120998080,33207976850400554949313,35126762546024131369666,31731696813386354170563,37340155633507915406020,309522350517430324744297157,27747164064665387047622,33208012896797813873352,264782354121709476276443849,309522645052762382226627274,272037974534283957713115851,305891440447448977056438988,20771653705709708188312414103542477,454574852247034997724977870,259946060457416992473520847,1257898213499882300444222692048,154207811155368126830118547035684608721,2535607094258377719380438391506,162184477422205975481192584299027634899,3367308141019678125708656024276,1267801733813660833923711408853,170161874024146974818928713785924262614,152878502029946001881809438293377424087,10304662521891426120934952484346584,10385831804610435641393031767038681,10385831787685473950608843332295386,2227012525819863090485083991588901069462235,1355841817540865734381935587041538048269020,10385792168770284481455795869620957,10385831803404314033122381105371870,85080896432375420562882314982115384031,236623354943004590835308113878462896864,85080734143377149040987331453011139297,71786750255154611560057517348058438370,84415795567515961472821514555293178595,112909565666949860211867675157979405747067608570598,124236203214690940100156617822187967494631274519271,70157788263299990480607509934066420204546237340392,1125538957013644744832694192788707569857095777743215337,620393787762087935201043542103521454606099839816690817199146998506,2466261898843615327814699457260,18256159483010440717150310149135086,92085665628277265154093866732256488317313629330160,165506167989909960657036322374332455666,27585344862694772468870785960680180,70157788263299324487405764427816379472603009719030,112544190219492215484630932111354116133993624836856,309522645611285702908025593,297428516934256595875502842,298637885547795384210627326,88064038137256063600734378833785194520983415823104,4468072241212070658,2476177510334555939558418127619,37488252056408374024966,290170533230540537913678599,270827720116710870238632712,19797979183146072394007623774640906,2466208699613469670443574369036,36602375751213432478477,155536227854777360888154419647360277263,304684728327155587584367376,309522350535431527503633169,309522350427358332196887315,276871759891869938404858644,170161711725236722125543041313559026453,20771693327044815169850804554177302,1393966071762314178257234696002224296827671,307102579389785553017772824,1285060426521840917223159052494453521685278,706470171562447216413640861789610167044150202883644194,3723878398533872721526152502052,286547594045691218167339813,10142205174656370341023099225152299,1219712916790592715958150311037638016408366,295005647204103772118817585,295005056854223827994549043,4044307961255114455027606929605663479953927654720903976010629800663863,259947093583189105867463480,166173459780896683451999504693614680891,222469359995307095705197372,2297839181240535336194228263741,309521760131525973862292287,3367348036162021218834153347904,1546370693509470987077466575958852003044161,16876708009309730823519814302210883,232135009168202183385455428,3367308141019678094922330577764,33797804220431612353381,166172485660683059953377648982088293222,93546676387874284066186579062459590156997438479248,15416493386689754300513593473178515,307102579389785554091514772,273244834823031467629714325,742390227875340043556783302943728669988693799817092007,24340010752750362258767647353641897,81756933848534357692519516704634182578,421298987737038121557387152628206099353912552727819740610118458367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2364420312684135746326035761407974695185362728106845689526695122236341172270506219384316170792272924970191818229837450066952264220346629025670524081891863270153369765829119661038727406828098405477594793112163725641282270708905832595137073874706305851065717058978276390573206537598273993669509738789629858434658038349528090308721342820567529983108517605756154889773425539541506570979292457390670107984883802293241701447857890663895634053212597105960687623028329874789660006394895572986228504049551014528441040165684434793041773283372920255845629103225894283826024796906805277492127959027519086352704873956199211958788742726760128107515461080745699823541242344585282565624308865488763086895211157069577123020289035382792361943004049048108415783417745962534902991991602958749303676047071573016209446247467125888232012647749541881925512339317930229428384834291982113278541093483287188433087784752908659745085628110068161649209841374515574030767834225406773497733323688853402348536592836743833890508320738383017498093776385135436240350800971555705070235877756022727323522943932112398865131927425008851234697995128101329221270307457988075476351703602377031002445575368013017296293890057849353337341426379720872646450536075948273128342613774580155473144837769861413127906021790314997022940660222098477670286383810141078360517284771641966112160655976827719313092450691837421281420910372591629088680962872090026267304773517247041406258716280724010402749361359125261002478507987302988883781687240171827504491083299685945544284884498732332000478050223850193148409671850397852247162829642241226813157847012758515595590230858991096721197321385463392207336428683122790831816672683365549075769392019208574730543891299415211934085419695399321814815931151773669896368667930674413463658220447255121002436798054787771562666578646323530233159755691130047896506409076843970732919025183394082286425877513839635469903079295942751432737605181571693563631893546943483148577015595719539251439420057138258946647257914595508637037269656247805685256568273973736092780994330609067076735706145945466462288492744821697055413846003243787872045636722654630262768854388053014148450996705355800746125673060829630014223194095732183561378714926250592799044582029042927898420729101904355656821367570728272081456034946779515397475399558480714780829309937323722199157376076782850926329975232716491546786624581445121049694220081405001332596899240188601688079473300667617053255652479835115813808434324463583780006610742935914005815238737196844844769159906768494316740602108829607368262225642448472164616480988444052985577534830829964238208537024044167145177042636009566119972095830215297844108240272487332967716224610668993446810260735756994171540395693014716779357414067075728216162061120276309783058736892414249143265084323462740417798456201748138759864311354385438091312690958560623228645587516354785862029599307602772161339898731235766753092229496648091714825748413822961093109575117222926752120855124468989865244694454431063559171277797555148007149320283192928592962859428353215170641046652508337919403332928608199885814435293532925661739148631835622825234448604241111163448417942581325049524125158180982755601005124637483232259039665284757238335394216727663745487608051172702646630456095231086550834223430317549117616096387349828641186318684478896657305664817611192531894038900146079816150824668423030425945989761171568655474251515712435454086955050395589058188526550829567367152570111408597919310)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [699378006488970927140152129851788232155826767128329454353442348034,232135009168210984311364611,1851340784626054464984206805778353072544772,2297888753102674166295080213509,696981373615975810048128034555024592477197,19797731541939723078021076520541200,257528946796050267701943314,1633514880913130091047262714618770631695380,1238062155109366094078000536664,1938410545323262848902126572510722506497113,257528356446190116398079068,36602664190497867603113,1393962083753946936060550586929083758681312,93547211888876636778753195139148924819112305106146,2416730996874286876269943758260,766317930897634753645851811475256495189806432121691583,147559886304580502648632154123009007042,1017785366616355736772189087924638386875330014583856579,70156806839923882990356278285335117566760517246404,245254654687379690741187005772173811142,2416739461273719729719708130759,295005647258153567938289096,28272909954656543478720735213485190330342864183655688403609343085954113023]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1019027233811050692928711128362350023482940091360263704120112804403123588766592173710418776588739734521028338299860450578020178498204695324606202782352250266102712383840264419927354812578878258468551123941397261898110496892293422612808646350546287890133242425725530155102816232251911574088155898097476022323541889918400869324415138369052176811386511699984870030306547518839524383375341457884440512695945248334844300613581847868572809623434297037894036044384388245752147311688429582925343461559370418149958531053979500510824029343096454115022062975525569535456644147002229547951675472069567214186758153547360592633575708054235194029415071453245369482668878943806142581515064139096282118824811904005776807429487567398765171288114694991778388839533367580354468173330485176139228548288533390811066457859370378014129229583413817470035321494295939914653582890876886815971632915719727011182633333729317627817876871360421008434256037218736286796485439896144408082754150331959899563894468177486653919763815229310038740065795944117976108184000495455488946493554845075229736398938076133152639670525150288071170871610484581802832689493490481523667328123045606082983052215534646340117930698758427245571413022172606794955100268703952882590224763711087963186911775328032582684566080612376430949636885630525983443791855640424474546490535705281182425247020101153588388636540722283091124881284022766549756292960448958303769441367529213649245159978412860326190870301283165699670438669813591968062513148884733907486106371077499261040215475907633964494807043685971272303455657267897390142901128814321957653041851475844515851469532486890962873198620431778683797494155993746254083477457508852309378848857488852074722755326030424863193669130855455796106912791803225954619750051756309122775909474088029144347615173547204437146167283037898836680860761221238898564173888657604252215835895267505236739398217873802330550813189912329686939007604648168077432970594717377012809274537913220160593280799910745125316602688705807488929223804278847409493772035515031513252717540251584260520850054729700048321918350349918090675241732873650630857401965965958286087716701303178842756114238615106547074232143118419890018598371466908995438690335071343037557287775352755589491602106855111873479432654420206317136236266277304446070691472247746716520179974102309165238271709397934757269462805933115185688591765879205860576974183415442597707231621382497229808341396291971008679404044636160988762479062785023619682480234413114681694670797242705382850886608073751427453974192451637792326437426091573535617046244002526664075529280348152674072616984194892157397577335234781808149824386605260264467202781549035069135954975453021336862283028604869409118313944780491979251607878344456932456387591908905235443254924740764477177309195100205348008698036602707952628919730840970397199193704180949399830432831458210503988965873649774464454172331044370957538318506)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [85373291807730593356068049417017867971049097861900091798003203,3783299521305122776650426031630,5709682303027043301730011855023843929941483025,2268149173217211279009762254354,473909547334149812540022291,290175256731939309749280346,37634672962157171809935,93544669299027679888409644946473509150324968824467,2387028896198043255503705382549,299840169314399425172872856,308304126439840662987021977,299849024472097779043278492,20447154954256502023191889649475230,37783526007417282207392,2367221851732320216593109098146,2535573241531181121590555877027,307100218206544119268908708,20203726411630141056462537541820070,162185369996787382841289490529268014759,1263279692931679371526087973231215791349416,305893801810840989211926186,309522350535479910310223531,307100218206544118195166893,309522350427382513131167406,3763492480676610742041685401268,23041728506160583048569716004265653,20771693256920623927917406926675641,167502525319324692124102191981284433596,20365440944062756615630682546511550,1350403942564537838235371818387785034735295,297423793973223811311673025,280497946928776286155480770,276877220794718876200476355,297423793991242609478180548,20284846164660682256897749648842437,696981374102832860234769138515367879941837,276871612317917347922943695,3723878398533656460770491014873,2525629820908836084483007717082,2357267558304716979222925647580,33945342142024709742517,11151712103540825691087999020226725076443996089,31140950614475461435322,10973240797101630572086985925557503430237102035,11419370053895270558379731935069133942757433333,2476177509301538271429877997559,20284846164661863190820631143325688,309522645521136743473455097,33832327020621847998572786104049659,3763492480381300689687587725308,9318494850471194658371137351871856345297139273385130532863]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 82264973386639235161616040877379468979708609896018332861945890852466698914821256324391436592822897654681611730285456581610925294913667460708752374788534183822426190631971119237073780285621600779842926890550674062140132702423026050846348921591103805738567110192036377831058367328351835552668678631720261974840300513830357831345693270469766419872588593019511949385260120244195700187574868104722924505999378340751851583627250489264831185931667244644671784036442972066803985867095795862486753804030707184014595300266260176183533728895639709347676444257074336577149315916101783014295435591952626937834337935873928732799747657216695645622976403956844717986755831836224431523782509482039908485279404665042532049202170829521221827413696331514599766440339528591151196537107704514811747972609942482031973051387560075189358513221798265638876066436495362163959268443892134855890816041789062798866988518543073677329440593541253126694397556501156879376940558241180789554002038172511044980534032882643723035677480186957755406277045333988391549560510524136193135577900610873881607773257183671140021946845825001575344301440627003399221604359122258731260324534212025794887902109085853322327075896158252942577754119318543136788723137568448745810863886895630672721971374288077901450320037238058822147585384744587912413321159730303035743356274145622941167374265495749306195093719227481588967181406040890060653836824056121490170722785914612612218915623205523038243447984321918583313249122355340430822695398482480949967970820517312675726487206003719255851501851077584276208556406597320636414337608734279512316499679059036083856919213615754172513802983962523993963923311347192361307844383779305058765411470613272354246876035938170126413143405198856888777503908035052017217816927374873045023323447647058920398044059912004605755103580617749737293434405321249542868818708163075459622419842573467728520999540315860966083968405767969654341035395751649462486075086143805037959227611899683217673796204312541014261134964934675149467311611470575796766401868113018682556495136727814710749181689223271458961536842494001704176406686928972355984434278332695235554211121996869554359782770854514982798919088714702457382089695369844825271087376172032294084839719040867385339367856609213949438594821666847919438829350862317558403082857223063672065661038360655605667958799473185271860254422156138337018158892200330596204700484129813091663528538763564957940869423848363107515607854347468631958779313438047760849476449660873214276030589282781457679669081504364621280528906895750161349583912072762870915861771978309245580637927625200547484836006660573878500646368176332318287178841285811445510847004644678115858427893170322761398804685058408377189537621964177847848495800061509394178065971393190421746126238916750487033163817243773864277070497447308432566471007625019220995166994548579069823694419518378341022479086106381854078831062626510954073662576908883540107443372059306154551515367704808792971153263748763249861334391896929417782069969764617749172788094364447343181492639470710052723656570832882396323178315629352984392)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [19797890041791246993900453969010696,23041778061239887655308564011524114,2971186667128732985183248457748,2466271569954772120498770583573,279289906697023172663287831,3723878399419406447471489753112,301050276248127125394169881,37783526022810445783067,166173459780907564964967657078699663392,30992789678531565876401078630064163,103022634471677679171782095022972641316,170161711735166838807983747939830865958,2505867516734332337680407633959,309522350283232149005574186,257527913670269359289573419,168162920219455377775601363216286883884,226096285172231957805473837,305892915628477941418532914,4708200490174587730168965176745914930989193377961111396421,295012731564574960190136391,33832327020622881016240913838121032,2292222449743672630152914331697530260070475,18422353867429172723648597384252500375158005836,11419337388782212660513435393525001985913266254,168162920219455377627991368633841360975,696981374102832860234769138482382531108950,37634745028553745440855,257528208872237526721667160,126291913823769722112944677404126486621,459410260233473144847769694,3050387023758976494331505844320,3050406367162404157555710795873,85080409535713575534448354480558088290,473911613621687650901106787,309522350517454505678577764,290177175950145438522712165,30107896884559181422694,217631442927400348351373415,34535439787401395216488,275661653156333624854225001,232139881090491989481660522,290170534095339424681730155,30107896891158667108460,475136182460442759760322675,470300479181984243061497972,494478995574276826555621493,479971885738901276459147382,2099763938070932333387689926778,1361294976367178526699416910607175887790211,2227012525819863090485083937539107129467012,3931929687973421565516031107205,706470171562447216413640861789610166972085984663347336,34978161645170424455305,34977837320018503049354,2495990595001978371716375027852,1263279692931679371525645197321452721184909,10973240797101630572086985925539460442811179150,1125538957013644744832532052337196576047737834228719768,152878502029946006309082059179198259353,3763492480381300654498920669338,2466273990020272877568820813987,295009336624980509334479014,127614975154847317939380184832885924009,15577900838654786720336648629002410,127614163531601055678312773031934697643,493270070439323704448000172,473927257325489637652701357,479971886423562783526232238,470300479866645750128582831,484807589702021300225056945,493270070511390095652692146,478762960676014545556218035,470300479938712141333274804,475136183217170658032099509,3922026174300831204135430168758,127616029998616332367294552665055305911,3892315615719255397562290446520,15577940457572337426774320805454009,15577940472081513693895267054526650,4044307961255114455027606929594766467870739062353742647884886774522050,15577900837447484358381668963328196,1682483638330546918688232574334658287542470,127616029879760787607634872989960806599,16949611782730574608389738698751146636236431564,127614163808926223946007111551636611278,1851263690213724078240344193877598519566546,9244587835104583728328996034019015050939442744123271553236,921962005609036087911129549693175211114711743388524758,1045432511915256447902407459933029994897623,2139948092096218569612143237457577560154328,1045432511915266371974460676423925157896410,127616192158830149749253019072460202204,4040868419843187223391062991069,16771837428415488374720427286204427748330217695,127614975214273275823504801724095733984,60264884848223842010313375735204991476347883262073214295220450,1272161182876387139500201484814552190291458146564481252,127613190015554160474871156413774831846,579256173829015874126038783817210027125018444740264878498226774248,2416734624242149630103517405418,34156746505225290970786595963871467,34535439787402737393900,304677641894839427003228405,6277856101157366717874136724355248327213226414948404339011,287758586387105632583098692,11419337388780671197390811569154514144370630984,93544669299027679888627526033742124661634535170377,1045430516774881512909764895010849514725706,307104351142046298202448203,696982702843813119293798148591810379391308,4090275999424091673941211455821,38569357697237297625291332709152845998441872005373035826159970,127614163769315770942289491918337089891,479955947968277950094254436,2535607095586705468466754134376,127614163670260012813214046738741010794,3922026174891271129682211676527,392929226726647975880302960,766340221295488978588484958836159526374489356179513717,30586943388243852857990029369287030,10304583307029900516083011270189432,162184639830034396645680959728705970554,127614163452351130285776161856374841723,380875690648611025629514490130366495392860388718700803485370431194002854027644,18256070345282983071697371538661807,3451189148037917379835218211513310625870950441561398148807184782107092,170161387038323221750367610713436856793,276877220668611490638078427,93547167004268651739895689222075524281123992412637,2971342618559409222554455777758,3050356800613450082207563686368,309522350373323924439933409,1377629194755591236724185251129220162789859,295012731564574978445976036,37340443892466804990438,309522350427393520863945191,1065687541961631483606607740951063230391115315319284208,2535592586705766480248910160369,270827720638989863851303420,1393962083348179875146639862657758921761278,297423351269384840448516607]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 67458641952316910107237435161716704468581958455243606319382770478822394922838602648848388770095293013932945516377510760894341390135982940640706904388185485587550465145677760652148511082327171649552606213186167999545567287598238315900013043799975233045119077067218314583722784720923126328122746225589632289442733187899333438204593673048772699980667300447681203848352222069929509093196985996051533724487890262770302852532687586028005524825086159804011254045250413774907076608900765268360031396133749926924174054430855334310639696020516930451438533426016325298554004703268487897317114836845141700073679600565506341557504215190347942343784196542629467913943464170332476796696358746738301832217300886304447522530507310996162209541757005315118068844110774516848907817894768066509475424568822996523950406381597254074845583536658078513028292814293302937459743670822224349452223114754312953394463901265083286462723271215059830471444761309452153176576512690590921065565656156067663124476244562646609728161564504836539633506313597354973045987831437561325050484613392575687035411848250953440901242639619834880949205678258178606975521589029983807845205526439554480298418794413546960660589918336244048369582378296233189564148733640934478770679966406402367340623614338445623322641642544100921815055352917625046772874615658971105819502965843597048468833801635650701496840391291434346454668609888078599962625227515037170189914628213236079829421816020734221010361150873973297808980139495023809050790959889313346015995915935205472852789204817087656297828535348810342905464807050708991724739781778440715387324406234658297920241263266828377921663664259923969156379061195368947218627109165461926847366717417384910185714844502694603182484842018684941497704756686754498008677656278579519040685871772110958313381632565794009555357717575618629985472119154371715795790903864533764629303471743301786679157888802099345946603768263565073180702829397698949154044677376164765587456108389958976014790059133790423150883752002221259488157406040909825559653513487015269937942324260017099236765809175966200966860649462418217880093835018838447192267280381671119651647293616926925193084032423732942443113506604809694972819642616865284410900321748947279594040563583322039620704739077364091514350111000971515716260676230900619609757813900309441347612877319646629821345735657745776358204684758743017737582101856817592119911604509679060017312027293713136450998245765655428553949124587341676741151371101107424660961503384052255365106813936397755600431346834692241844695113400172069562045980647139797854188248622876506881125960338733520112011623595978419811667937780925152177359406432810898956174073881517450953762991729188397161086078760554847794592084274631623345896723722201220425010004009651996536104173834341928997147058849661164114491172449759235571273801970617285960016118719865245643864292085591668711420539804322062613435679011774391625544543353421305322446303069342063790446491554362305214605603409157487441374683450743131919819686923376289464856553170977981932761464183634595563783373178470850805128076528370033859806369465788626284600837358298187520715165960696036422155094125301007741063595601069688940048532711376016980689234055642073229274483425162943018512141012517520348561581989630890148215263458363830268597318637495449699050560375377100265191874462068764862795418711414555749465774757497947741078608564560733283663687221876927254957055034325131668822595115095397033723504217615794162)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [170161387127415005894634888052086940167,3783299521305050683868794790408,24339891873029890508270741239013898,309521760167592153471820300,304677643065920479614214669,28272141500726619175547250228789670177935552672758449659234957194120798737,33945864616762796941846,270827720116697672877875735,305885979634685230510645784,33797732176031713468953,37783489987423336538651,31436548934596890370588,302267762221753456221331997,309522350283216747520434718,276876482852898336198140447,309522350535453520957973026,2812710998254018736017188758051,10142403264407387126731452153733668,34156647478486546852598143961932325,8564166801396982428139315817845917227525382696,1393962083591578693910183804891782958817833,85080734054259980406329507454762230314,279812310759717196690323006113727816235,10973240797101630611707111811769702385456685612,137394892213579680765689947795067941405478154445357,1393962083591390527025245534849910857277998,11329998260472631148445881274816175637263262260,8564183137609780791461230123354799455544844865,696982702843813119293798148640189428179522,1328619227943772031500840053561825533796936,2268149173217211279009762812489,696982703006230871793214337769265763066442,10304662521891426229021343541240407,11419359164856527252112269591301336576533373530,34387865826016434922076,10142274488417794773575698454848100,127614975214272066602537281915568005733,280496766211048174051828326,152877447344653870125252154419914482281,309522350427382513131168362,127614163670260012813105925155257983596,127614163670274521694351237299176612462,499301269460948690666627695,3783299521305122719464814518897,20284846164661568042922043758977650,309521760131561158234907251,280503998127444381971784318,280504588423245939216589440,33945864616762796941955,36454819997761696735881,20041199720407858049692826419077776,270827720044578493034308241,309520579377813059704038035,7356553320718434519687504871884099470827724185669857092245,3723869935610197326985517900438,305892030851352330064143000,2535573241531181121590287442585,36750364191117461693084,232140471296223759107629729,36454369591613561250467,168167382755658457489975755738896671396,2109681968446854117084629050021,305893801954967178574832298,2535592586705766442863904203435,164176939994121418006511519848099488437,20771693323419070944847826878735036,2327559415213290843119338660541,231605383173952464286083073875341238239025054950036373913586108158769703461581,12668358732483435236403707635035471379588883150,309521760077504773130822351,23041778044314926414897535674622672,301056327482821820817908434,51428246217545300508014706334757034775862688712166428195431137,6277862087102697815919763956879520846662925868184378450703,28272977357815627448099477023019453102634508978873376732650671385699328948,34536232493511633544117,19797533476369140695613616439698361,309522350283216752083870650,20771713123198322489190257431290817,1393956765138023519500501265801823294071748,2278081712621916259063003358149,301058098604442271745057736,170161711725196826983272036579162465229,170161711675679225411856825583197496272,305893211515041631793325009,2436553755900015493228981953490,309522645683363088961086419,23041659202071155018391145358697429,85080896392775852466333774888106894297,5709682303027043301730011855113918122049315802,20284846164660239679069400882586587,2505873561363520493809108526044,2317700629729882789383269000157,2505873561068372577634639422431,2466254644403037800105506776032,34805427035030336991898036299473889,301056475002731210129548259,20203558051784798244775939197117412,297428516934256602317956071,2387030109404047977767654925288,272037975092747905303880683,15879459185294083261562702769874759899877090285,1045427858481307711296718567406825912083438,696981374102783342633197795423546388784111,162185370066125327062785836501350491123,46493614581129275589540343033492003834795139559525186454676350779698095095,2773112635984218767575747273721,406213244093423620266140666,20203528323086868904244343497303038,2466258271770738380369882522623]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5730011393973223619487013742074776279272754298402694633307243916923317559415496461172995909240601956782334913846077413189685688277416295849084109466016834363179418147051758197298445515844601289228006615986674162945020809584280342525580091012535801286244268735456121093050944885890500458479097962202158006136484638876013098909374063130461152628909294809288980661318092302033711370882454803315161051047529611631767083688927566821303141514130849419417846966924622700039250640458760959140975318645432185726859525720564091184851652952481373033283834317693616023292651372735762203478620887929562404394971109353536864026918112117671320437945597290304313006385001124622295867723589013959968130014566744529622409478144389635027037044111691598235889833148212995300896456618356027456118343569184225379328553558519726935845565607358067367348824212424212845610953606909041444878534601169058166504876115521779560263307781046828407786436403910739376757689204443935944162992298045370837814306627954460331093489611313429335359872976408736945166219569141097844656638132041272394333934593237872628044946797553026425542805224822282325336289865677614981860935233993536675975260677083296964501534274280277104840037075325441183779547817288098536070581987493688325174638474762155307014495773431849504248172570689024578858331286322777549159343614176314691050288186735771293969969714143210421407313062546256923357351942898340421289753138839223111511420069251135887048972275863252517029125472482890123377071456111345428209017254884667118246304427647908680515812270844925435110157044755753144941476433392973003912787651685149651111665602150691264983944531877961901011399776372329812975579070331398487891348995978585041738859801615814224888389635279604428793832842693872633554677457848854688935619120663636582945241529494260493865064227779380861520723730848524131704924914551782097570792067337018509843342404000506761585585810138551606772968570419811014318018184536656449630798014858709769506888199625084105309773023081344641580033504959204193737231140450032846610695665673930364046692627504892625213459891274813569184484785306852980277592814918339427829707814919126992471641497304855499367702624224969042332244470061230500527221589445860512939507866494196050882016357216168811991207541075727457589285084270964990386536973573433873196134871097998271940570113328307823300452875619673979221247149017194867534721384870588338071156410003143147362778064273303196860442931654916447937619576101975372844603636145534312517964731833860655526462020992823306876690588406769801089839711546550821981364057246293375208805008670742631166203900456058443148878814274277931459020840741161121962824789951945470782281471466258986304488317259480261993562605087404697126027800061477936254065438615902042596666934616595418311999894697639501351436424449067237991816696459422360947887937417182407941372601524641553520350032037377869705586802534303309836460667544825103668279363205332288572203847466260609501052345359475294460931582602154169301813533457127936769915290897865492686328706718332821878756528832783629713654990033495816528448481041797793139136554103475782623918938871833831394515796107125532738238489551178857392526804285397882574551752231158313780595440224093491704763190535213729758993675958370890101846893767024699735329518272922388)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [301056917940763960295826432,1916611204244436970792642747167368417289218,1238070616261937829774353146890,301056917670499597967959054,2535602254127106011259098637331,32174923050122514113559,304677643984516255468397592,307103760558005563345085481,2416691098189592370070018860080,5263476818994392836648084941240071403140949049,93545516749123960473783215578922249382280687428691,20771653709336485052612970624853080,2535602254422253916438451463259,170161387157175133533975978598580888668,301056475146855194298426461,6866253562329629153639882986821892024511872683933952517218,170161873994417072833943271585253172324,2278086547882454810227791373413,19148892559436278196900187464541288,3451291181373977959973080691237551014443913119638472539663530034373737,278086146560290307428066410,85080734143406167983456963770077586539,257529536695482281176867949,1143455502731183456435861761287048111644763196685427840,276875449691088621100901508,10883961592393515176935653098496457722015261840,85080896432375420562972393574148482193,2693845784153945568554172949651,1045427857994480343859085291175541022991510,30586745259802043801457001245648024,6130727549039081084663511098223884274162265892540074337443,89162127092199142659202523788638188597794278122662,276876482798848541182436519,152212184260128029954776365501509543083,2307797108825069738643456795820,11374665109682405154050474024944055231610627251,249917580774117165003100735619352634548,17282514677053410103883984028050613,301058836402145420894839990,9655496677275328908412272786711738,127616030018433044992785455034931356862,165506167989909961247422204725585519807,162184477570773288781391506868415767745,16949611783395188794495026658153098056706204876,277159615279532289384752482317115499748,170161386642136465275227773209457730789,281713513864487812422706406,10385831803404314033098185406981351,2297896008576269410524477957354,3451189148037917379827545193960387084469245686892786014611716902266096,20041140299284644023675157152277761,138255290126095239829295029126491546885,6277862088932027966333967394873891713482468911787403027734,304677643984516255467873571,473915451301185078440502564,127614975164743583222915950165960434981,170161711576683920953522681025149281576,1263271719511053698690475646754448039388458,3486308755401735835818900071728,15577900838656557824017485021881653,11151712112846557872709387622422332434146862392,35049261689694742664409618054456635,257529537037775644066325820,26566248156187234837821,3070196483124643542324197958977,18661797771563159716468668592301379,1383075040069103486712565381982068866458953,28558900489821015503961362915042635,20771653642839071557758240893707600,20284846146524433545214508183233874,10214977356039682403258874383018677429946295648,2317695794469326204028762203489,20284826335856732030056890752542050,2169103090184600058136874722659,8564183137609780959860970608509609967591662948,8564166801397063270535745577554367375051892077,1176157438439027450944571241924357982791023,2287990063768978781201242531184,628659075162012481974766330111080095080782392222071972187344217459,2505822781018139749862755804549,2515783127634544668126258144647,2367224277700905151633784055176,232139881090439204602029449,20771544752475598870049586455520650,20771544757314843923370255388255627,20771524945434970303965188069533068,301056917274132237923657101,308311357635548745169905038,308311358410205264472974735,305893211623070826770736528,308311358338147670435046801,305893211514984435713844628,232139881108508578425087381,281709381793815301483144598,281713514026667976542922135,272039155990699149617014168,1393962082049709513655140960687247794120089,272039155828466208938665370,232139881108455801866954139,232139881000369410810062236,20528096412485771998985362654373277,1328621222029194257541211750999499858781598,20528066698293033762295662835148191,19229883503820584066838328513832352,2327604146206774641489642268065,18256070323517890667673397472798114,307100218206544116047685027,232139437828081297414202788,170161711586566885986520914227554690469,170161873419968162431595568488920393126,92085665366937748496480118465605760762706546959783,170161711675719122472751383146485786024,170160494612300657682253632730604512681,19148862845247819802993957906949546,11419370061867636696852595951751422361840133547,170159439808144518242739642991279875500,2495990593821332564853233460653,20528066682576998107303284540712366,11419370045916900747433605476689468086453446063,20771713063960809682045636934903216,20771693301651174401563847221585329,1393966067056379186639483052987239349888434,305893211316826052109542835,20771515041914656020911993760261556,11419206705730752618904156228476586174057555381,20771693323416709167122424749106614,304685908342177009932182967,307103759981406268281595320,20771693296818570590451874561795513,170161711487537727472986688580730496442,170161711725219797164158548074173572539,170160494612300657682253632730604512700,1393953442635971234255861840186426110518717,162184964348595311136460916043357889982,286549217611371267902940607,86238945395231562683280108851854812062137321956800,281711300255198967276512706,170161711487544981027399942411187660227,162184396332156248638394712743722624452,11419206703736585868947532676568262677182293445,170160007824566649727988502188437546438,20771693282308361287729780426286535,20771693319788160820847461108032968,170161711735163216163099988497472169417,18824344281917986357102609252230602,1393946130421413306309956414137721289713099,15578703124154517507980249475851724,1225144141651371536230944862937715230909901,127620736082219999725084368461275080142,20771693327044077426245821416875472,124238924613477565415021330500529384516667891951061,4129911850349087022102288147926,11419370061872261591359242589977054704783762908,281713514260855157166187998,3060299011276903786747347772895,170161711735163216900501368288514680289,1393964742534457083734110066594524107384291,1393964742534358035231750112671490973378021,70000534785042972846900372243902296144710675709490689393456337981027439053243363367723732798247183871]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5349982652313201139922253391164412942410667090493154783239547758608205506705625042960382501849321258916565803089728305361344792983421332903721490484312493396335380247780824758061498156060078808236761428298518980754349542803099343018792591143369336921037047664870217373505118039282256809751014980102514554659724854514297390602067506579353433791188722707522322059921749738647939893324906415512272457486379633383629608002795131348617893215232552626467953049685629953586540407804496462064736872384089992560228948684420948360373740293508840184248090578424944621134879008716570573921186347987242868474304587454030290304785873222091727819961427884525637797192781087500049354581505775869919429939113179958328068683657319238503253575927664470325005382698669790230506509759160545232145807447186254089483351877099572575589346060367611175870505308764925149273852773762768669351910627703384174927534937041983985983332701705599091601236192311422399494951937806626918167447921131455807010392325843810177658227086264111115065997822189221517674915887301881832254722281182821593694722509995090066688946375530238742436465051147032170280865656934627859676836208052614351575716789486662515569873825767028472117172241041027744090586846759556858728088711995306321441531125555983565755205744960913968913138950938779374450435389285395247246442985159693559982317853488677710079986951318489049949802260374525982914811846357892556687673092522973974634382337574050752243268507523705340270649279414779710847664468876053286729427200259582153555759015148576472018252254350139598549933697106174144822559838290111192332856979966721003443189296847876274324560902130737047475720064922219518343384800239512020616534530815414076257861365828268315703429633971550003617467529226137774460154122619471559938193360524503033736449871983752144474241842894889953293276732416467104139403034298614566795036794728647567747001487501402802598269441271960905136938670052539991205116311515288845575184283626965998616477665980479142235457592602889447363041464173819034801498242305076112026001548325506984427363600347983237283659628360494724651004985600397545068617286566985235658861427751844262480147210932076390555989879161686915882894676631367277951481216127045340442941759026109474175869365427357885181074344210398545328119002879138157430151587738609562757130895273478886134639847608874322026033255832158565674451189807436889083175509583472689100449741218252676995867069107425241876721427559309246613190297661998022773023202682272523238197346775159432182811474360677626626860652561836149490990554803203426458168077264287385103271581931188580237569318518219667874722869471349210156071283009088241891606102931822713331731523746449470494572742816585030880214645423634706693994143667515507314267246948777389690530715714674902980899016407055000738805099048979805853670438492857772381162930187326865086276582302425339775610438156155970537740998743954220815948298730513180463676636078322647007353363827901194351665229885601012619670945857215956845770486681409630579571494493552936499102968746241791932552576663986553630595921351790347257841000226776703074119390101235546385587052971333078749996269320762898527049296130840944064051168409054798039838001029329347377957542840515704790604301720270924215454602546596216798217984014459264806796316063599610035021441293603751141803454679807150839887927201082723023459547452051666342152885285332233579387721899485032500284213454010683493592498403908485201420150868239675438621384277868413628883897113447731791755727438596776235117308005601659121220684210634251578034429348739043559012)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2278072040772619423672109639213,232135010050949497161688750,18580846421902980633142356317578948,162184396351992309980552058704588973769,154209028357472144237690945126067611338,2307798319964750843696910444235,305894244352561382026782412,6130718568842404510864169448735121497587184156329721112271,93547479214701431168619674352892198001902000973521,4278474325141597772667568858834,3525793483219680904740319930068,85080896392741996492780444898810439382,814208413159539446518349348261805634617961653341660889,170160494542962717298256576415331788506,149553728228927189481316511582632552155,132938378350958520847093678841813542626,20771653642839071557758212707198691,20771693325835151696646009111193318,499305107032317927720134378,20771653705709264871911314071496430,1383075040393938994132938748310602558383855,93547256441392959023712763460709563413700462782196,20771693301656340156448225863149305,1551764695848003534099956531090337271785213,170159439808148143691330319044497647358,11419359170177658016064783698922264445349963525,170159926635467216174263571892079175430,15578742755162507290432899148424970,10884010601031585976279825414829134669454255884,2535607090125532383735942489869,163513705497222679170080038151276996366,4248712981639218249496684766992,1393966071680808191562837427456962051974943,1350389321056485097616539351563469281208097,1154365404869250423395879088706357092591398,696978712644440504751394697443645699270450,6277865082451953982200470774554615089242433534817165289305,11062411096161989970016210907707303511939524555,93547479546819679820616466034975107085114306111455,11419370021325858296950643397526561674218088436,14935868011535154109889696810369903994817172033505930582590016986804768218367181989887]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1340617127546625638371758020504867096400786872966995888572447150416931206590083096645840261258464323955394608695078542476085334743705359370812744574521025355593344960689057469434804998798090905211912649677701114080826290818979804796114852803780171834282587408118632723857727732006450465095131426272789868589645498997177983285304666127922034265211248376979476015860400541430695909800592405729340516647101181978411941987043486071573250836391319465262302787616415982334858737264085210934932914447769145430137806952526103794557173923390029772992757719630480750353537135248879729937654774027357117730746593691688014505613072566365569538194315893646882550147031437955296135772348640965265823315839631978665408880993366033265573156104462505407489467492319268450964446597660877556508455463953020700271057070281880765655848376577027732631458108514762439557480613651531420394431741135116762596519642456889130719414037613158448469540965408975327081897477971250127080019108570357035984366029630008287756885393254908795828930914317779511057907120244152081964913831290039787015602098018607852116257216184561353748379593346180876962941747397857826390336949969301541947339209290428509210972509343935804365637067849956682777544581717260271980075419843058434503715701703112039026038080424654574889546694546865026544590010177215364020599533942745192839925396270294345327615989957984419062645573476197201904227589540293846963280944855233124452965323041714885773712050643126377821452951578942314703685660664096023203573680047487928009456284690756823802716555535437996450510037502322369145034308044537846571910046665675716597834127948330840297447451926957574489065653102602859997971933143563215141672698803023904143136478656882296572733788805168233853998788086826444723415157313452423749872082748096400276075985517108390077372641448930032303271785096881154467666848452800291352380381103078195001290146492236478787154826472483801988107207183553714272791550784605736012623599917847511148239506779676440851413404962073248759827489463610881513942076504874709193506188116523001410837862696507563151651287122819808445013477537015985409851629214932486115084147014791152940535739215510145677031410599691457854578582017016516380438175413224872822050117353533838462525627247982498534252814822209736383152293784513839841071309195737483668271237890469748627547656996660486987481610107586871441938471303160923504992412829190814627783629068672918807260367809077657993917433360768695043841984241592539910641033526537137608862803190415656445579712359394652465549031699610324811505960503797775614275978824229708378172724843261464797077319539243846366350197323284103614201139899891933961177521940645790201784478307987511090872389368179170658263291860751602759502204400013047824579009004718524459141637437943472045933059321774293802453961204698108955495355874184885351098877828701170895886663840581944356133545534587753323975045259597074551673098493943500144736857901671331170297734073078098489790484717057908958076627378109742486144842102153610303036)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3451223707651088850421183935147765737226334810774945183968472649869484,232139437827973541248018605,11419359154224650595231343345338743225113913518,54640601636440480550835251905709433984765933691797603220596915,309522350517454505678579892,11419027014041464830124499281952619067513678005,287144239879220356423263423633149569211,3931929687973421589707434305725,1829538788661862260409382746227136337946815,15543204014798708588562679961880894380670257219888068639258663028990735755191430588618,2416744297862550051749718403281,10036380811067627540256305822907825270399969490,18779476128124294589774916313937557851185227989,2535602254422253914239428208855,1938474340153106203218856338256224802449624,11419337354218633886858150914663298063804934362,1393964742453168938214129637697174946982115,170161711725236722125561055717168785637,745380823994949494875600669898207294958994474025789679,5709682301697815305945095982120036869661141233,1393964742452812406646964523553144748550386,301056327392686045588662515,23041728536384761556603573106813173,430395450176852902573910264,1350368053002934120327908498618140164139257,302259202175839142352333050,7356553326199199464149581998926380889080499465769812371707,1377626535569432921160978983993820818974976,1682441102953463015569633340165081523169539,766340218976015414811669760349829670077245172831004947,51426725805370768604147419890897586509653700961360094123960682,1045430517748664940343983302474011792681326,618761141774405239079106001179162865122993056984344173414287419769,132938378350962147772216547311561484666,421299789931011988065138427282497810276193245409937820833591110028,18580846423115005920092534415042957,28272950305708852889433005896068035507988672689876687246306430175289158105,84415795379304339637605097185131407860,421287737797597336404729637929962993842462556751528356329928043000,51428221532991640678579462541753169737564155055316927219935739,17282514684307702891347903476935166,17039282992726356817078798062567893144982596095]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 35284010264507939252477075247673050592022035188365314469437502759607326753051788783391264189537775192573029760707228942508969606800575600735734619756507961416788146762242380888634202236413832750957195293691308595213372053313039553231159923140699992024392654080254213679088838045403460802074521949989634021715176712504942286893097098847976371366586789646831054973142858091667404973961333599293152847841040499782169749161637848159683424163099632096377738424345114559383019342211473781308409555879538587615361783114993750713656414100027390640926082579936573972932428410723890761746607487762595310482377318913216981810915943538174208228203765970697573256476182554262378671515035047191005965172954522240429420169222031895005003911913108118984035867277785767921674730758406447407382692994174678241736647495252058234195426247942032779943997221304040980024340320462108253495234117245120443833776794026141644130697676132178431765518553934458438794710604104303012887218584864286892981586808292655679339055685213678280681377851494944057071139716622354942015886040265628804761263109287741271995759075585498854461541487709573042417208959589957728263097143815347644936171619383188404669105602103636820874288624187242031824544146627782997829705693688545362308997112124514581361360081356880073552560945803349071807081924969646354267470751061777817078215335982823456239546887114820557424477116213902960654837785856718350338980393276894485757360885287787998985118529480353501186403091419534016879915720912249511735430442551479524216764530803725051651080772998019194001461198591942208603972656521623183314851710488063627329493293648152507704024297919065554861764460311451556107753068974634618184340069673180816065908569151564040037729278247714490844755145940862453530015387110313356693745211581895093599587617490373183538132075778570113808569506411420069008731075563998273842585001165469883324039303672495303226169819540573736704907075318762821017078850541957187966972046287853883974999087279656052011618789603192073239230214713824951126894783443967705297936699119418732659013720337416958656341488569095276687413298593514673720035610328514279658794119669894747760816274498020203226776629119239771798279291317713926256943288700494263180996300033997291972464017123485336996223663698760711603947010566934778899554233293462399686694180537525136563853426067229017847889993065179310635573234793798504405001160075927512591386730056668572567049647935094711854235591967072252074833041158795076844988848116266037858863068257493654055192942664735685465709604401932204985486991231617899614765268439516587064991447059240898091379857925768936732815987536339037243791344394566917667244640361156713947242876063844120413229504411791651131053635298294741368365658561880217915878148305941982883478348846602321895717236060151029635123427584846134976461922323978450085203879848187031316421345267483010560641574824669149717631431913667452131893080181384731507963852003725543336)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20041358196077470579637541043972647,11419027014041464830128130486630040645330185059,18580846421902980849326133547641700,20771693301654273526628043620100966,2505885650621572507310127459175,11285522018585428446139204355615511535522163570,295011698492808666714123123,170161711556881717356112336488862067572,20771089137344715140966998586174326,1361283676712061783007394327969698007755644,3070237586602510439711037303678,93544669299027679888558197762846223138686866729856,766327430836688813281338958502432493151305070980017025,766329623089144809635716313548491769662755000665680770,766317930897634753646014070784738511725100961528458115,6277742340792741743644022823436072867892649463540326771588,421296977789440521508416687647081560590410566164310740645566131077,766328526962916811458527611266057473085427581958663046,6277751320258801504711552266875685076735522229589870816135,93546096568499122269984895498004689036782200597384,421290951771768563618623006383347808169500603914425420117873437577,11419027014041464830124490132025273938095287178,51427534974989332760370914678971598349643288543415552407677835,3451284598551764623757417874713863319390060156718209841279813471349644,6277676489913423901873464179574381506043381138592447245197,51428197013062986824357716842065143799432248819760421730560910,28272411106775509876640106808227080388808162549916527570085111805214894998,19311161739785215169201447395928983,93545516749123960473783215582759172149612274166681,37783490024808343317402,33797822252425529306011,32765309057825340238748,2446427047164985207846250490781,2535602256783437157868979104670,37340155633507913837471,20771693325834560806309912662518688,36750039964923468753825,31436639010990706174882,287751944694438015379024803,297430878387744798961609636,19797899942890167070114329367948197,18580866232573486287597350386936742,127615705381019007726632168358139079591,127616029998616325725529838435775065000,10385831793732907764429124641893289,10304662541236600490123030164843434,1328608592821474020621880139935701079698347,10385831804610435425213651778186156,34156845569445014745286324091759533,10385851610442138243741011269168046,421291956500377056936179674129644462547608093636622317341463456687,1328614575321238522494210215934316895022000,164844231270081557963657577983120190385,16771837428415488374714377196798035795081210802,85080734143377150074437397927974022067,236630168445999530354504638092465023924,90988870116570983261181663162023036522833246596021,696982702843971594964000974377687752780726,628634167622506078871802304357460678562612157578155082341233372088,479956242719760796774640569,37044521275773773949882,36454928037952054373307,36454639807575902661564,232141947360030813906283453,288961608239590436782484414,288967954225796567529434047,2535588957566403742007214222272,20771663611648758959769265593396161,6277772283674071635826523782373709599397591097938916846530,2367224272092770590698816678851,2367224277700905151637542153156,34093708813911246154694,33797732151842458151880,51428074524179985673468630813531255621165611326579770211085258,522274697893261446858845131,127616273427155327669698433426777746381,1285058432436388985455629214868030910540751,10385792145795233564399451903830993,309522350535444721640582098,766317930897634753645607511361189031943012438336515027,231605383173952464286009430280664096807198619286821368070781681585217885613012,766317930897634753645608135284178938185906334081133525,766317930897634753645608135284178938330021522156989398,766317930897634753645607739143365186236557853861850071,766317930897634753645608135321659770970877124097780696,766317930897634753645608135324078212905916741152844761,93544669299027679888379863058907086576826973072346,470665730119670298824925262810018062050419789159245463437722463195,470665730119670298824925262810018062050419789159245463437722725340,470665730119670298824925262810018062050419789159245463436648721373,93544669299027679888379823161551044107473571589086,766317930897634753645607511341844742963516494664149983,93544669299027679888379823161551044107473571851232,766317930897634753645607511361187556077359360774089697,766317930897634753645608135321659180675066765392128994,93544669299027679888379855805352168889050851027939,93544669299027679888379823161551044098676941761508,766317930897634753645607511339426153256357109846092773,766317930897634753645607739143363710406935774220757990,421287737797597336404595539422238027148841434206510249538771626983,628634167622506078871802304358125698218600208862172406226025884648,628634167622506078871802304358125698129464899256022067357688966121,421287737797597336404595675567753558996153521843437824199497493482,6277676489913423901873465072317333641735663949033258265579,3451189148037917379826447774256497624876729753577347275000059771268076,421287737797597336404595675570413962217887548806716586160267635693,470665730119670298824925262831953001278748042300873432761637579758,76737569289856699081030554731135247577898198427016122424273903,5149771101163569798117804477301765719806980944164209658419718745140208,705972881816602762853085855907743816169399278935973976554273876977,57052578247684068205641519097115983035261518667780071931554802,28272141500726619175538260532307585438006899725853062535976450584239582195,628634167622506078871802304358125698099757965090902000625276333044,421287737797597336404595675567753558996153521843581950385642712053,3451189148037917379826447774251049784504239597217809153090680848821238,3451189148037917379826447818874322242111617152164685612741889304210423,231605383173952464286009394355856966493456682308170696959023182819817175952376,28272141500726619175538260532307618105113799587681335650506980465727941625,421287737797597336404595675567753558996153522728881539737555971066,421287737797597336404595675562437539627243200729373994697364515835,5675490061173007274113811271444183398056903579808446931447951364140028,628634167622506078871802304358125698218588119604102360723845196797,42186924860731963786181054278056064778652872871141490265570403750620310526,28272141500726619175538256876992303811970833825544184082014006344272980991]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 21193818681563194315949117013804304218887167162126801649226352035814020972145096636215260745816400679858351968519934967416367676781956366209281431465795651634960817612909058224614441583352432867269776495026088582434550544852493378138535245708307836358501498860411325708477087856909409558538243801185388399116965081269176864132698101087514053925670622756780497039683128217228932291832763850240613316961328847657714715818495054977157300367212255861948394832846882507296586632652059653005264786954147529879095141909168966236964799275822838867557770041436446274011593413552287225174069333705047264943080939207247162892072800166470980314795862922506393986783661997065299361070123732877927775028630154066479363872660203862418368920395878816719059399812781542904554165000053870164260735672518077016374935465819065044521375942673506855030946800527837628572239334690807519988825985493168594633229398218434880829415029101730921250320711951998141396119683060519184918081239439616730162706305391329079540537388903400967859384965877309304714685814382737600387736276033973900782915474255506653425566945928545128671786496753850870598589250203992444907013864032357656875134877235369470650137669192250390760065838336957988458686837486808840532424709903562117353762204373383861055972873609568983545902231878642247485533010785693653033050138761215068702394447827188366142766979587421500523010059901783487602833607467651456919527003756182964757666340178138612445286326374860685462601409405319903831129931967262864710879871025799537014221311083336859346057897795916635047414220251554208692424381322597705345718818809971940670861630224700348609324155453132915066308612604350009363356942934652532135735906216892667271150171856441522910621365419338013435902212862916810919914801005479834897007397366240867019065599995982114314378910502594864886893847906703309920256985104276937186370770950457049213953603699535609839693495606422545711276192520943058355320093876033225443153570058091196466920679212885472216391161330042516019546776326690734822484052691186479114926554244033124285990812699029937092084823075911892083908864180819634444343478776041830088905587896559385132591224581881496210653058500375545592276100466204920899803605174297283818597460323140156936552244550151082138777662812946105361206893072817926288486923913041616880750582391264893249747438350049084554300480551686406383345108632570602875331280136036064064568136890574854288992120258605437960514282656848622092785148307931560497715191800568593504204571837529352335246342074228710236347958103664585028742527451209816703686340471222895263333147533653063309970053899807589652808940050166154064262979643972509307120877680039325426034934573127499911788632320081565712028525924471584254757405874355992274248759966276192259288775718395086362985566710465318892498210050278867265647927070666917276067332312196485957421963129264342435829061419919212896422987909843552751558328703412676975912979007522977502271479037864282441241440890149863323487498603318804625164420647802983981428949731904354763324102389167102757380699353013121592317555436516709831041862470551793265448554243649558891715024543204648469850487186520186823436845453247791885420898573256789612192022133504003213387821088794649484388528026070772428606146706257890642496808)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [510157839495379243836644523186742176184771544777237399574477188096,579269030902869897607153228881402748872945684617383141835499547649,246086461770797641894263881394492522219399184043823445707437266611808749366274,5823977114272160701726947061100598351203594200216213960682640533007363,10127496851972691210785602763544559908534876822458583657476,86178330299878266949839582020231647731029572060149523161918469,4745371901156310201197799250996471257673885671956953454219906624957446,510157839495379243836644523209339052113115114616512036608626240520,130089346144045516719658412369343649590618891496457,192982786982122999137087013792930797526151430110738190530201336964521145320234182834138133,11748971755482364666434938003516275221599026585131854780434114450456798439421000347222793154735127,340178136221230596549907980834484892411539397434491493556544739102970130377755,146896894968793071845748444816874810396,170159439530814513534167307791238179869,42187652884605072015566737622171348624393894009454090771810965055790296112,2268163684311957701234832452658,91354825628434349714041193250822181683243991968823,86780932066475388303167817808267256337626685907646053442432060,231605383173952464286009430280663873712623713737927137509323957071024493603901,54642171181295582792328575956332450781409573198781443949734975,2608795791721433202966493159706001851501518883762640508192913744917557343707868338,1267801728500692302524211703001,421287737797597337136550892369598493034760848473508173979535191312,2297888751922082545584111922450,170160007596745785438565926647235620116,15577890950852574271802042950495510,379971064951444492852767832812980435854026850722370195021660001011641900117286,1393964740505938774017878806535055207312703,57052578247684068205641519097115983035261518667780073542167872,1393964742047491060968185275242673279610177,1393964742534457083733076958854403825085768,19797899936848342291484760625655118,3451284593328382296355157729156161227077790930164879432649897275206992,1377620553394256291543318514600877785886044,92451130262393450290341799060920493365978625748317,5149771101163569798117805280281040032309680175745746818436251735993743,127614001311947981195214242090575867280,411052636774753270959320467,766317930897634753645608105632855508107877952758132116,11419027014041464830154726854661562487173721500,51427534974989332760370914678971598309741652604123915424902557,68302419764418047686179894188078219913636633962568038572764586,93544669299027679888379823164207501381268545646040,766339853600606125956143689753380782648966526146620893,421299789931011988065138519839301937408851210974264031314113900031]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3176262817440423636760643373484281268860608983206315105993195679797193031916604879076901547666499680518048214880413144640311530867043119390044709674402290569831231532552878118147964192282515801089554882327620244512801657186297604226839451928786829125924185391668345255743636228857991949129020792439225097062395870815185647631557969665130404621815703791166582433584656857278508686796094524751977951799405012423749779808009687709515083770977364803985034994057426609139609434738848449669822023385274312824748244943447379756646698789055026944769701252830694163938318141181860554342740147546393572933932497193819479412279530087826720726644919382810968966807437972279793024265499672512199415808140459212976330270617111066791878011366967943679383481599236510062209222380940845972715333731532163586452117003526091147511894362672026419561662865229392171795804258480442860191665183155106554115582328526552349859698555204118770156527485538953013168080122032492198210955525612069062763291909152474902274438639909344562238915049781184220856445459392237811770552509008773306312742661297832424999763198136623881676632619434390081846842615371943032794094985740688938874185993988194870307465143782294530867333034009682402519000127165008744350389293848303019325275605976930288922674092637173918488796076453248892025025009963082620110587733089073938805745704147260019917882847300124882530954988122730081997592251900060573907383925376272833038784755857763718795601301053567431781961342408627684108660833172502119233081608543219262665042231067677337858662263596512352150635360569188509655901155512027256408064468755314990779138361234791313500356510556309603228747443277763537988188060789606253460097581311172699816954505333095094763033474647881675470035805657759270399372647516372071132573128540207487112986545596901770097440182686576662406431264463144762120686240696857532742526825934768425091926753279575538725751260339131328282367601317027103771515872767102073874476958151682668791072040623379445514750232062784282054129246530725138492338160439232963000428405607985843869563842795024136340202740489036408829445257211481675294736229361068248457382077764760725727752318631031968675787154909372170952421739332602123082515673943640764172123419322128945226555036376795022828639446186526872381573976124826754742013853620354877842471977354707921096589029158479291005395281350534728402724378706301964141155123508255616896704719923394982015738111282621505486400089550479101788705068265043478396386034466737915113027987336198875324078064052818920186887944980647602530665660184860636416502891405840175450163462397782869837840975134536514532639668667151121107989101042171888270127308617551395275746184247268139618111724856468954167313029148833972180279357433920981310755991387890384618023794907087406511585773541850742906762615986667917272332336259811441527847897704011695348221208405253839307666340968210626134833180242485080036683158376024429975268898541936967268125123600797089935334343581728928284205584766178397947866666)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93547345410230239984880821503098240065054532611628,3451189148037917379826447818852540180185955167544065832414558691307315,736405378715251183514381747283717840674703543900319573,93547345410230239984880821505459423306489355218938,155538256422585332187610363995401236476,162184883218956898300828842489706196991]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 13407289458057067275451188261516441447354081693721461342179394530326701657580942958919572282485122792255011920730852448943211418891499345141666708984811279657692166763382802735952714693872542000339611710032536181527199493972180237927485892285849582624854302619510487998392565748069091191300345890076425958837870778429445693286027997205726295411710996830354450919947874929661971431536681063874289899626963330278803983411651040734774308454051395676628951008326038291381719970635995865674843000996168612539871708232368961166038983174974997140817930393747202044469346472067927080531441744384944301797134569399351654331387389452349283056501848736390832808191502805662890752637459796199594275953454608401814069021177382072909459625944853513295036062067058244603229640331737582504146967002116051352804299157299156779597141743510738492426091856368833699422403163513845880267804597685869551742367556183128378477869962739109704645827916182647024340141500485410841377736980057896123889038440632744027854665919069343946461810653501689851250626347031602134279671726029913904876290561678621014911824424780965616283558144593237484241829419504010800457099041187325468259822915217226859512293933388874056071855321416529726671084488785425204820651649009090774719512948630214814881595845572962906279528088647781487443750586724995806194269209763776323538998903731371887164058989427750599334180704997939465606211359099352294706165178895721154361779143706746786682406991284134810067139486341280579582903615293842909261784178134464563453855758004018403474098028741154295743725536768687814769891827676404126926411901002310849187554324836668566347830451760095395610959694334147955146006596585293355388303662728012212415188707531976950163072397710665586921181788102541376710049236468860266500620829279074945230163719069894883989866982336995391452534093227037281198429322671354674276799218833789247838085337183980059561301843404421542544242043777837777209986588119631221064919251793952851840334578729158828331615760155309622622334208090394771762078777300733318907871831397651354903150610094004564393640834798184315929731796542740694702132869263048427931193725648258593133687598397944962266984291012494856626527873245119642393863135020943650815463570585924574139838356551133908786782869185619287131929809907033222489939105946954931753093379932072557008837505444876259586960565113625648827599289424825695325007532606435306673718807018777765899610901154939893211682584831564142681869476993934187725414013448890699781574198059843716855116132227750370899868391262487688718168362695415056020092649067864229831601916839059692115046379976714701762972283275986076635850780714671564574611409163876564079797096490489504830067522953765011077824277021153626309255143296541263682637881592410811647856870653)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11419353687772246091904397155545404949343940835,421287737797597336404595626543164995656134407117661281539744248121,51427633054703948177257846290111296967780449880500707435393522,408134147613397675128028404039746633633763025927583730177395667450,307600678433563631429724746879829581859730890037123340303803499217508000248319]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 16704790408150507835941330011103076150877897990696921043652029329696101676494870883827274151191723868744156159044646956545347346547341598947333793862243404227652176629803612510229568553296951337874991118729263549545131907849941388263801093711090283018868217361953367658277081306157135183773616506759804437156789000596525789976607943880220683009216848444614798232548264955790120212848137547139747530803845060493469715102444116411559650778194369510237631988263968969681974544657956858029247703276604506805241457142904255208306545031141885101480743179735651101200495413045887345601088471726376823589747667137472310271978654781964972665167676344825829810771141839721172222334345936464731057808270843782788549108723726718572192954736496948952920206490122163436044229130784490908098309777509305287835080499013536289101854526057911548551344312652346339824517437940189221300164077220446357925504221874500554100392488097860773837860389038192620697875937118621755244475371688125856581472734492389457895215101078349322764795144514816051229743267774154381497427616155436139221548751397069768904927098524118322611436953293741150284125633659799762526251079054800746083011699407268727292216078202791030709169829620412767947643371355260236104935727354493923287400656022278864121318876683804584847255912283527994431654090734761294191436839028055613143739365319236794098039022991549235554624288121850138599448901893336450078593094109707015593806099017460463327603973919326175643750398750054294022341750409390789456943570370560953758849235751169839323551035590654110431606115694273082193181046525885059199549993538823890688742268113714804330706131500213718493668240085426060545099819713987221672857716529642875969975706031680919178998486984921906856291375163469258563317926497012768412401410905390730407165859109164679335762937657137435615251078440139666135603786736241226690372939137000561796311841280989265270756531158059635607132379448457695475341106558078549628967989287577993111486470109166972936889872649853325219182350855206259731733353023407499657542140826152831961593981696793318667896256432860517238826388977250928754412713440114104022456410221924018270227858566358622278140628626067604934518878850037856136078167902567526863781731918811474585685657027101353896615603735675801158110094890913976998832816513491576683256090943458685256913810916418064191402512309514253553801029539998220753792706752777393067931649228261297534361975154161062686323974452932441447050192699285922157911852533485742175988876837706945138927981986203946749841570397540049480843108388376856299938455175320978901996649556122855470256793140661960487687301141306391780531373823895283622494238718377403649676712365953030695823529566479711182680760643264167905700800388756132634682361351525536667142693576065703404711823086946370268)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93546319575951107576216310867583969822498754573013,93546319733844784364692612884377130365250670867280,93547211807208868555498397636419986050977241150310,1393964740830496941759333120532939886572392,93546319575951107576216310862271307529270403707756,1377615236157546618250171076597952647541616,70000468035449094661316995625155370044813126608948827557929294661840591598213349890201154306790011835,93546631987833706759296717707744897193578085659582,8544979001767176493113593386926838690464767700160127421043287608807194818636104738025588134654931,11630822728845593323952072179478218587056741598270294194550352206928025204654156745696948720875790120816139270354579757464513803845546996,1018640841396262052994192998529493101461866840811287053876053867017657086220429788770521756671]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 6686310618055433693143974780786128249260863264654113391453286069168244505449137553914110720617848218919717309840916981890512504335075271312742396973571666469907111909094588668390394491671527096019263533096760332179096465341664332548024349813633710527186727305178988529330038759945377454937603275678695581536838927974281880415210614518968214358661051766318831297625093922825180098694898273590674267756123441230240593539303053853141117262712623501413432221107842626211662610230218328162248662312832666777133454405217111941200812623106410075797016168680452835749945335129494934933323097059230507581947424412880005751810990618819923573221964681876588285870159213663850245446065501824727998595387272747530502878347573700369189081935520879887466515630465852693953892083972199648800368800529385442404799014126620635857414752274448935624072009456596846464904159096757998231535456725175861581787134952552399885012390882414434606682710317835728844060816890075226914667434479597445189486605828464727902076416225149084591114775439751598345806768654942836995915123362196077661209401096338383391731759540883720717803005062591956334178951914078782892973696636116341489127585011461347275974782897078460741925154221039217177473103044853713655989725480089467834635766521872280413030090692401471862379750957146451382591058335726922841517415238204009501906109626942500468991723583210524518069122514520609558942261592692659650376604148738734558931341215142124107891683268581387510440414766673805691701439043158869708543194263945821095601712181257712461409255129133964045956677777547264276758105078357140500828600274600599705586848040708288803704825233004003031056991674701838761151286881959035407080871234312827551106636435083031285841697995748379201174456128580820483756296144047641618384271597904109894663803992312000205657698104660386928495856829666236133999391327842032519873307753703989112134252498887424067995066041867172914924829397582344789546619989453323327154223911108524101841093407052835777688672260979749848651696390183427380402071550801845250555106233906622701957112115305735593651678642343443415722215922953056182637210284780431883148386354124637014586879739132839324785660282402450720547622737830666481883686032449285378016704760035337404783042111700596826157054609993286769152795320694519273603145239111198581712890786235808806708341868325997644015920727867651512219560403548247683941612948342861127641817296632300085806812180413193969790421530553173813698533681153842346479206989331868533103672310237390888615270988818506925776364714687865938392395150724695044921615716581059715373016975539129722189087003738510194281051557671528156971916011975813743167464163792481826351267615714047305099183375181063959741482632068450995723536540416542170683472583460144273538314198851829375239818344749837118136997700104422629301172925818473194309)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419228463861219186549842633689870058642125881,11419027014041464830124503118875386399100417324,93547167004268651739895689219713242119597307377028,43734762904072845055503601616447508189916664111919429616810992621606319512,35452243517630776449440642823856893482896250942639323339171337255755542006768727912613669187673095581596236337289902727017983]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 15205399944723517113323619027392283877793451991844985455063390580573331474519389644566049296583478632908223627700772019708708546706329384671654180225239351350891559847160916509933545904388048686723522715049968768071675606213868931635366918963522142407348241626657491650815062674384021186925094904657374125098571159234117775574103084154746793371375217512086738089762130475241461162839742654907501168167755986873729483916365158730281057972598252249419453140528165159250778791418558331989921009840945610744301711971006680811626955101029379032460211904844987312238746400033935072830733839087525914504444257130345745686951247414294936681914601349667253852770589319011322519148704099790597216151583341334410369139431725369329679568427764348805896447863081671345554973877864319846057660554774032839499733195087135801923863891924601427641406188542183311109837204300122157915129810566280555792685723259063326354137564598989082533078054353065204037901557599723723259540733903176142371388790848167125955321551594103423261399337598504830774635987429757354856485242101307322794647176422207755329146314367657765326731023039708319237585718177496649718229575903648615046824638195315276719814921333435699406228696649128378254839480063821925810205657068802683375000622536623522858178293091931033401305323467686735923452074121089057643586566462526622235822544342579445802888090805285206845548308082390884898408411505313643826934870856923630498827002306849709520863438478258356928712717359592121334878611206338954359128868202712440408766508117955744232846306482560369005388985691895079830919309183830781472580048622893121415572211519865426503696844630639312451840831221923903714790932923399534298071342039207622515038258873725643583051677827837285021655053865077081221052031857171664732336960946139103940894912391892886695903611351084095151626471486128080753531208234640754735537006302401022105014032612578762213413563430511301982749019199601698396194361585610994657094955409706260846138787854590883126545158152775413440474213991212866417985840333427824148814250359746333878749503888498299080069419679977757984124590502996517764739135190233296546728218469734674104508469687146014610728152723337977412517195066935123664846681144784588187242094366681793456734700264385211974591684971674874759085034639342095925140338998031339378205472998156757990152697135286268030202155808862183872011931631098815575293650597538915933884306516643176872365243414769354383243657395158973030031861844624207728344022694104279670238670078912059400856955455744442959114193887450279644602356581248559752475834935499564317294579638518272352500555827502996471939870582485146739889058891050146321658649691489403622579593010191004269361853383874802715178505845544492641740)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93547167004268651739895689212481956313116577806250,170161711487537727472374174842152302507,93547167004268651739895712195649494758907712550830,25500360374113355585894220696383846770585458927488699582727471409890175602210217048063]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 901192128348032233171902664117698132447494426675010077553928609522652216288210722477654103740166020917116252660436885598815356110950509798587697788190769289211977347092948893214379800183207882955754219432723362462113417016275832231003310371702243578641562381351973249907010398071607531901865725124289047372396004221842358755066885875952131466352777078525364032222218038665957201917611501173093488163968694935739057026367715438275389633387444596296431020812425217088148589391275417682162932791503636086526578789231439156077265434996639198469146311537143244426610202029299505715115727528379148698315418221814156429884508150718885772499572476317562038231493388750543653118866038463103207101448441693087534945273641227420850822817881807482659266609892432591758374180267401506868325349055172636673205310255635531592400891589264399900151956170549805882359018806602153436079668209017406751803465064901652496854684230860910015298387471113450141365968325258529678303113642126254983257767182752181794636903268324533948458634686476357330247463728076328794803334754321649081875580851233833750906657469014843752978112468974466144587021305615140813831126394992448883897349763219773256665104929034204739237974018609325271197884730070224626066086126715545060840920613733924398252307997767148288229979696907621060093543047811521787125130868420428508218555114401740760027067277176527874897671925663116616619661904070092374029121009110591629068250686536843470238970851400799293061552538298920081541622269779627157518756325635050322269799777242165249414016738624827811056127735654012036495953009711614541158423298171227811641154374812369087595402845751517170591843832409121352804168972492950558462968213622511292573877090088017622424453477441344039585917820892148151247120993163797778843305561585062845146699495794221113515647642955675613214509008183696132899995381902399030913711362822353242467329574687417355441179197740294778051443609439853424778811455055646301683315112001098378705671860201263139585573223922702138954047339783447815992342189645003071712069254454620044732823247705918174612702991435199834113182516276774245302431209866402106738698219555654971312781631697004092552785092512373146689984088250239182145105661824652196260352171185144260663948231519091440281928616829404216908784269101770579327630973691548895408145855336734973843057451936079434220639509719179444101186355468550469865003972207258858912758062717155664419875230419754764178396679089661960921561566489131955564663449918734348990877519659014297541330454387413609807804539748521823780432427357960203967708528230337586494162240269346514190857395133423670900630662967848321704106264000921353592289589258796789030485121226674929237754058690194864284371181)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93547167004268651739895689215433597494496691403237,23253215615125655836154740686154439457647972471261460854229192562355705191090988038643,51426725805370768604076620550270283849577642156137017755875831,471631243708007586860943686827127154481264311221014955286970373873240141567494036167649588555684315550357864845818367]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 462987887261765838987705264695897374834407666646717930934971686876031027161098958199801006531778352046051590285402133079679245642962805808679793661361933570572275516345741627819176254541538678108989202778195657604509728833818949025341868437813996037421492513807826403057716711320853986876258461698212975182321594802682724580105035399231215334832943180774655428957741039124481984917958418199282924033877110326680620976606761527043449295379826821012068691273744615854310879618416628672936662729024259349903668591772395300813831961332737221684533976184105632648573018907382521282869018473839660762970577268432096265842887930010862392995777843635894495651733790368722744280511786677650406552548721663459990586967641247885140582102970056059912925773752794615682641825171640772636923309856982672554606940591041899335281070581994501912965336295360045238705844453322364650181743497206565942131597784284941112395180058443542687198101861518720301704634513163369398202924685093987841634919584047344784284055156822167004414626766109959923191433473566889899155806219597517598685846837404520473233205104772487038853211493245192462291502805154003070122318726004801386445396272157684140014629155754277161270548443725888920040630069229297189150748863420355284480144356135496060843570824052938208959205975864416699197602846846224592921369781543577983332931564328052641184150642547304770028709542383638344180673464849885096620143828576383919745267489959203782681394255690163156483122181378680056107092612575763225745481104324437072693259158149294867153560666620913002103585287727560798792075433833809383182279348604340872913594434581865602972582653789419432650353970768173879065137964515845914161536452212476726637346489026955498398555084130803354235344861048380957416878486213157389026700600123517973902526967794175179488239546346679775399890340405177778024842307632029252140900178271978569333471629604685101965596273635620781910154478994885847274374355787857368228393008439709247152638280921493803290288414692882036238161737083248785113887606788691768502661261155770120554107376846052378889483752941728920844653249045706762103453152580016664874878907844514586931878952260852163401522230482830882254014715652460077046027878590569111011318430158193812769988794048258900866167073543176907710173760673536092478900477066920810238116107045253407503245767290413498283532468693479971078060318468279776054635177542541455855880363147785323775551865569235549003709763300820474680430106226200010853929132270984048692039050991583459641384331972967901950541650540455177109415466346176848969268656978158138905283048406202822135060056848713054153798599908611868898935022267089580087139590250389639148575752206312403984219710439611798587412905269497645631741)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1393924196049983499771055924319491447503599]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 240 s21 14848 (Replay.Compact.unpack 240 14848 46202943231053201381871237648398696603801473222949411653336870573640902287750882195295854284425877811819618162850284710477925449088106800471491992619911208164759646107690106343620411902995751951974122978575399571759344652211518171183260119062535056498454444749826039353187347034754834683478981907906532031065819769755955081876241701127266786685137950041579648023544293001364345634392668102791570855209591426015003463287038485672839128783813548379150427715792074676720091977946476462400498026315722051644297168434435964226022005809384597207668469696616641092802110430698853494992640075712566072022347901540225952679929507784551426186993988418454986902644086873754598259931757499017968493918601508987972606323887233346397701664965125142110775476428576308896390652153853212921844094827889482281677374892151179126569455686815571238355731480619524558036566056016845184471541442978862331747341265263820334629090230237351020117317130102621137539146376032544384326817327414270719707729571307475957310783268289801621398420355949766651146409977617714448076329435818782767214427315965694895511236078424020909130383002785614082977653380569944727587999339346896045683448648855109604246754658859499740211867784355462773965847819538369125132397545424563174421609874442844514276838628991714533)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996185360901915427555878881957601699657359762128896 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 15087
  rw [show get s22 15087 = 115792089237316195430448824996185360901915427555878881957601699657359762128896 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have choices : ∀ i : Nat, (115792089237316195430448824996185360901915427555878881957601699657359762128896 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=64 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996185360901915427555878881957601699657359762128896 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996185360901915427555878881957601699657359762128896 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996185360901915427555878881957601699657359762128896 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=64 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
