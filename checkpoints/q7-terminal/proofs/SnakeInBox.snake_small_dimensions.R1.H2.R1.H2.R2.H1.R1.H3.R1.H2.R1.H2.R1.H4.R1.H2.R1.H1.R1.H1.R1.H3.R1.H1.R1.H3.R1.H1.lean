import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 13745036271621))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432581) (leaf 92918464454789)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 42333143965709)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 42334217805837) (leaf 81000834017446539126980612))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 97316511015053))) (.fork (.fork (leaf 88520417992841) (leaf 114909770817677)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 85222151577731) (.fork (leaf 7748434236364146507923) (leaf 1220629)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15944596496403) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357))) (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (.fork (leaf 117110136283283) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026202252887867526) (.fork (leaf 7896026205551422750854) (leaf 1253401))))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 31337759301653)) (.fork (leaf 31338296188951) (leaf 48930482233367))) (.fork (.fork (leaf 48932092846103) (leaf 31338296188949)) (.fork (leaf 31337759285257) (.fork (leaf 48932092846101) (leaf 48930482233353)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 88520954912905) (leaf 101715631349909)))) (.fork (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 119307817394313) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))))) (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 85232590957989897410068490) (.fork (leaf 102815008776339) (leaf 120407194820755))))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (.fork (leaf 105014166282391) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 105014031999119) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681)))))) (.fork (.fork (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 87046201075363972919787536))))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (.fork (leaf 1335331) (leaf 21442960056323)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (leaf 55528357404677))) (.fork (.fork (leaf 88253503491431971867082756) (leaf 95119098552483)) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043)))))) (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 30239724199971) (leaf 56628540137507))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 96218610196643) (.fork (leaf 127004935774371) (leaf 127005338443943)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005338427555) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (leaf 92919941079177))) (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128105521160357) (.fork (leaf 101716705222793) (leaf 128105521225897))))) (.fork (.fork (.fork (leaf 128104984289417) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907)))))) (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58826892337187))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282))))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 6862972516324592599178)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (leaf 103915728511147))) (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 103915728511141)))))) (.fork (.fork (.fork (.fork (leaf 130304812916909) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 26941189349415))))) (.fork (.fork (.fork (leaf 61026184060971) (leaf 61026184060967)) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 61026049810447) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 105015240155303)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695688721) (leaf 62125695672337))) (.fork (.fork (leaf 91882494649641645491159056) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318524493969)))))) (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320592) (.fork (leaf 1466419) (leaf 63225878470707))))) (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 103916265447603)) (.fork (leaf 103915996995733) (leaf 103916265447573))) (.fork (.fork (leaf 103915996881045) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 31339772796951) (leaf 34638441930791))) (.fork (.fork (leaf 34638441930775) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (leaf 66524279136309))) (.fork (.fork (leaf 66524279136281) (leaf 94300641436780481642561560)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 9150449853405433495704)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916399583387) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 33539064438813))))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723570745373) (leaf 103916399665325))) (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591)))))) (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 105015911243935) (leaf 140200551866543))))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590))) (.fork (.fork (leaf 9371810785588483047582) (leaf 1613893)) (.fork (leaf 55530505183301) (.fork (leaf 55531042054213) (leaf 55530236715013)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670172895966150788) (leaf 70)))))) (.fork (.fork (.fork (.fork (leaf 198) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 114912455614601)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181279307) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925)))))) (.fork (.fork (.fork (.fork (leaf 44535388921869) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 1712209)) (.fork (leaf 62127843418185) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 1728595)))))) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203))))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 48933972369477) (leaf 48933972369429))) (.fork (.fork (leaf 46734814781461) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237843) (leaf 119311307530437))) (.fork (.fork (leaf 119311307530389) (leaf 121510330785941)) (.fork (leaf 117112149942421) (.fork (leaf 119311307415701) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))))) (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909905995) (.fork (leaf 52232909840411) (leaf 50033349713947))))) (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725718605909)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 123709890928845))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (.fork (leaf 9298167940976408625308) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 52232909938719)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374)) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612319)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 1843297))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212113)))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123710025179345)) (.fork (leaf 123710025179297) (leaf 123709890961569))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))))) (.fork (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 55531981545509) (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 128108474425541) (leaf 130307497681093)) (.fork (leaf 125909316706469) (.fork (leaf 128108474179749) (leaf 130307497435301))))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411962059))))) (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (.fork (leaf 68727060930605) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 130307900350637))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 9298240007368016167116)))))) (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324327)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 1974385)))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185)))))) (.fork (.fork (.fork (.fork (leaf 132507192074449) (leaf 132507191877809)) (.fork (leaf 132507057856721) (leaf 132507057660081))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))) (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))))) (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 2039929)))) (.fork (.fork (.fork (leaf 70926621024313) (leaf 70926620893241)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 70926889492573) (leaf 114852675792889672658419804))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))))) (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3293443) (leaf 3326211)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3490053) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3211529)))) (.fork (.fork (.fork (leaf 3326221) (leaf 3326223)) (.fork (leaf 3440913) (leaf 3457297))) (.fork (.fork (leaf 3358995) (leaf 3391763)) (.fork (leaf 3424531) (.fork (leaf 3490067) (leaf 3211543)))))) (.fork (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3293463) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3195163) (leaf 3244315))))) (.fork (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3375389) (leaf 3440925))) (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3408159) (leaf 3440927)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3326241) (leaf 3359011))) (.fork (.fork (leaf 3522851) (leaf 3309861)) (.fork (leaf 3227943) (.fork (leaf 3309863) (leaf 3326247))))) (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3326251) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3522861) (leaf 3408175)))))) (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3326257)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3506487)) (.fork (leaf 3522871) (.fork (leaf 3178809) (leaf 3309881))))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (.fork (leaf 3547567) (leaf 3178821)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3490121) (leaf 3162443)))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3490125)) (.fork (leaf 3178833) (.fork (leaf 3260753) (leaf 3195219)))))) (.fork (.fork (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749))) (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3424599) (.fork (leaf 3490135) (leaf 3539287))))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3408225)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3375461))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3408231))))) (.fork (.fork (.fork (leaf 3457383) (leaf 3178857)) (.fork (leaf 3309929) (leaf 3457387))) (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3260783) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3424627) (.fork (leaf 3252619) (leaf 3375481))))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138823) (leaf 11275395112)) (.fork (leaf 11678048302) (.fork (leaf 12214255623) (leaf 12885426183)))))) (.fork (.fork (.fork (.fork (leaf 12886007872) (leaf 11275427880)) (.fork (leaf 11678081070) (leaf 12885426187))) (.fork (.fork (leaf 12886040640) (leaf 14228217940)) (.fork (leaf 83572547584016) (.fork (leaf 105562780467216) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 105563719991326)) (.fork (leaf 139648580960286) (.fork (leaf 105564391079976) (leaf 13892911144)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 105564659515436) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 102266795671606) (leaf 105565330604086)) (.fork (leaf 116560447045686) (leaf 139650191573046))) (.fork (.fork (leaf 105565599039546) (leaf 139650460008506)) (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336)))))) (.fork (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 139652204838996) (leaf 136354475212896)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [9, 3, 27] (by decide)),⟨(m.upC 11 0 [9, 27, 43] (by decide)),(m.upC 11 0 [15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),⟨(m.upC 19 1 [23, 27, 3] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 1 [24, 27, 29] (by decide))⟩,⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 26 0 [27, 24, 10] (by decide)),(m.upC 26 0 [27, 30, 18] (by decide))⟩⟩,⟨⟨(m.upC 26 0 [27, 30, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 43, 33] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 40, 36] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 0 [48, 33, 17] (by decide)),⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.upC 55 1 [53, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.upC 59 0 [63, 43, 27] (by decide))⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 8 1 (by decide))⟩,⟨(m.bitC 8 2 (by decide)),⟨(m.bitC 8 4 (by decide)),(m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 4 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 15 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩,⟨⟨(m.bitC 16 5 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 23 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 27 0 (by decide)),(m.bitC 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 4 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 3 (by decide)),(m.bitC 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 0 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 3 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 31 0 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,9395867650,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,81366276542479,46182978195472,81367350284305,151736094461970,81369497767955,151738241945620,310099059052565,327691245096982,362875617185815,433244361363480,327692318838809,362876690927642,433245435105307,362878838411292,433247582588957,59379802542113,340888606314530,94567933251620,94568470122533,367281180872742,376077273894951,376077810765864,499223113076777,499224186818602,57720213548,62015180845,53959954478,62015639599,178140481753137,178140479787058,230921334984755,459649822396468,477242008440885,512426380529718,442056560644151,477244156055608,459649820430393,512430675628090,477242006474811,512426378563644,28725121085,28725579838,398961164933269543421546560,58794086465,63089053762,55033827395,63089512516,63086891077,34536232497912903700551,178141555494984,178141553659977,169343313154122,239718501879883,459650896138316,486040249208909,521224621297742,459650894303311,486039175204944,521223547293777,450852653797458,521227842523219,486039173369940,521223545458773,21745864791,25503961177,29798928475,21206896733,408630210234900743977504862,208931102888031,195736424386656,208930563919969,477245766996066,490440443531363,477245765029988,490439906529381,472846644777062,543216462696551,208932176760936,204533591281769,208931639627882,208931637792875,200133397287020,490441517404269,486042931925102,490440980271215,490440978436208,481642737930353,34536448719079703908466,244119770468467,230925091967092,244119233466485,244119231500406,525629111111799,512434432610424,525628574109817,543222907768954,525628572143739,543220758188156,244120844341373,239722258862206,244120305373311,525630184984704,521231601340545,552018464051330,521231599505539,525629647851652,525629646016645,516831405510790,31947657351,33021399176,31410196617,31409672330,31408623755,33021464716,31947067533,31946543246,31945494671,33020809360,33020285073,33019236498,26577834131,26576785556,22281818261,3664450022650534889795930886294,67385397399,66311000216,66310475929,66309427354,67384742043,67384217756,67383169181,60941766814,60940718239,56645750944,302267762492004626020765857,274910391472290,266113224183971,266113223659684,274909317206181,274909316681894,257312835670183,279308438048936,266113761120425,266113760596138,266113759547563,279307900653740,279307900129453,279307899080878,261711418069167,261707123101872,560817778692273,547623101763762,547623101239475,560817241297076,560817240772789,279309511921846,274910928015543,274910927491256,274910926442681,279308974526650,279308974002363,279308972953788,270508584964285,270504289996990,560818315169983,560818314645696,560818313597121,552017925607618,552013630640323,379611858025047785011482821,3723878398533908715133967536327,2416744297419774144179768430792,295012731564574974149791946,2525699939344351588941450088652,295005647204103767823323343,311907879299243541086212305,23909610725211147210962,2416152788,4026765526,6174249175,10469216472,36780085466,38390698204,40538181854,44833149152,3490025698,4026896612,7248122086,11543089384,37853958378,38390829292,41612054766,45907022064,129757137703153,120959970414834,120959969890547,129756063437044,129756062912757,411265941475574,398071264547063,398071264022776,411265404080377,411265403556090,391704363136410020340699387,31289353326164871090428,33650536567599693697277,33650680691583862575358,394124871286943072905269503,33945864629959086248192,191337842970881,200133935993090,186939257491715,472847183614212,481643276636421,468448598135046,481643813507335,472846644646152,481642737668361,226526510551306,235322603573515,222127925072140,508035851194637,516831944216846,503637265715471,516832481087760,508035312226577,516831405248786,2525699939344351588937154498835,2476167837747515523381427867925,110874169622,2476177510334501902959153615127,2476177510334501902959958921496,37635807919851809476890,19797969280835569446359799835005211,257527913381994995692802333,2079954478262363281442927644958,2079965361398734984301899256095,111947911456,110876397858,20203726429766389912307142815322408,295012141304800008190693673,114094936362,4209126706414113260082641113387,28558900489821163078034899138744620,2535592586410618575069825765677,473913975381508598435877166,2476177510334555939557612818735,494455678061052546466844977,2297839181240535331792960917810,23041778044314926414897535674814772,2367220645020199975997378335029,295012731600610359648588087,2060145022143449308805405741368,2476152119350389026210031046970,2139382855178826834701491671355,2476177510334592010144664064316,2436553755900015486631912182077,116241895742,301056917940763964056211780,2416744296976998214624686018886,2060145021258005580073207730503,5709682305685905030576451060872606052309700936,291385511383846930658562378,36750364204313750999372,295010370147117758516138318,278084965896596592349352272,2228553225847193157073919119698,33650536567599694778707,31288614639056880046421,3268312835528038054057002471767,110339330394,102823137627,84567363933,116242747743,2416750342639168027681126224224,102286266721,113023684962,102284235107,110874038628,101210362213,112486945126,2466271570988042016593917645159,1709784646780773366659653855012440492937577,113021522282,1862087914042038434918423728492,83086161844304760700203810415336296815,478750269027835068952154480,3723878398533872666537954611569,102285480307,3819501137640591733,3070237586602510439716137668982,2535609512110016986025940717947,2198811231504886504404969623932,162185370026511246986551563982979010941,113022505342,102285087103,2535609513438380717716632736128,2991065041759606170366186557825,3783299521305122794240196153730,470287788290532664729211270,105505984903,20771653705709708188292620749050250,3367337156862788469287586763147,1938474340153056681989179226570437772317068,3644777174263631533926868586893,470277161668759962972721550,67797605706495997883648211980384342418,301058836672367999631790483,84567036309,664302963572076130396118206641637491347863,3070244840157428127491185906072,2535602259293131225968621687193,102283776410,696981374102704108421036125896660724355484,85080896402656397139494066357909393824,3723877189608053071708579172770,2535602258997929222622722920868,2535602258997929189632809669029,170161387157184808187556202357419348394,102823268779,461828407236833154376339885,3535697001172510454354219766194,3763492480381354750471275680179,10304702164991478401066422056653236,111948763573,301056475002715806500065719,10304702166201142054406405964435899,37783526058004213338557,102286004671,3773395998924588214412358717888,37192671763905632932290,111950074307,3793203041324257920268678074821,3783299521305122734857978089926,2535592586410618522293267632583,2535602259293131203978389131720,3525801946881099906468214346185,3525797111177821447951515521482,4169529558678970041954773569996,114095002061,284125610047548079492993487,3723878399419406515654096589264,2357267556681259363553881133521,1881880445346907620353327534546,101211345364,309522645665377284733538773,1733320387077744279796490441175,2535609513438380752900200042969,34536232493505190302171,302259054439693164347757021,2535592586705838537843216519646,2535592586705838537842948084192,2535609513438380695726400180706,309522645611292299977789924,1733320387077744297390018793957,309522645611314291016176102,555392668548685884668290331002590109766120,24339961175909654795021939850645994,101212262891,3070237586602492414317411733998,3793203039553154298817187156463,30830530399284500837764638853992944,25151356598886822673028006196384241,308312391481982579375968754,2466273990020326947152628322803,70456386216624323759461067773664432631,23041728506159402222755218484400632,2535602259293131199580342620665,115170382330,3367340786149004507199608328699,24339961177118580614623374885818876,30992789678531565930422283925426685,30992789678531565930457468298039807]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2326612116116219011060448835391251194441050938867486519332528425695151533066559017102310574494253611277453656504311635000514696292154284286087852695774481810084150647420720338956077615826134929301733326057703398013221883669215413776868811649344909507301950184319577093317326042773208399026063361505126137642280648492771394857344247696951790074677138087761800449688786463970888795127984661935222608137044077982288168208208669873121287714705219448308724350733562739695256972291110157983053727086156571692340088332188019920218363742068860509310023730452786305658741848595922820661759779647098468186256576741603636248743511753034545852836113204525655323659895960227828145087694995157043033871945195061453301890695919420783578709793883041662707000676096954089112772536303622882372447401018317566983802649398638712460774705338216397991755834872661523359003368919516899634682333636924373626264622935707501858427050259393939887570343580209771875400418256306565156226528379640913248653598634851866511878554873593776017137737707981311835000137779077507497564554992347266204259554254772875094419105006053035672116798594071371842036029946932332800369150964372127441172725215329543209325203036388596746804139958752818714979851995191387443668691353672247180333890575000514081340965863323757747428814726813182690850967253752497384091586931235574873483876446768158492143463137912418966404809821684394317131260774665302970353616218869084644437147794775641751837441477804647345455466414061234925890526408411535710570695897961037597314170275148036675169684506596514629323680212364310411197703042349235877766198079003577837519246096148707493021386820778332492968517408179791540489668954593296224362616103680343784980699192126041232184401329457932598992645375220432744307742504681035555946756538546056863146147323634746982350129631961627424530845693399431203856198968018181818179668201711303154603451993612289623903820860026156517464375189341318552082833463559661640734255414754638531971531255795585569520541959257184520267776469041990857604317450447331457438064861299292471058085108369999087412352957051820706808125263444701217372435563149556138231863316215304183959037745922414715106301582656887364072984403669307166866077115607295811086140246406307843661886171794829096697735904592801632643972739256430052517112743151728179018618760633509565378299299351822445148298570749641898304942612266467536411277716071053957811726273943397132096198453760020925101304612596974724211619362147194106945374261935104675546821860220216968639560895578117609315783843748897681222549576025606564261285813148832596505172984255052065030782029369654449943891005220305173445619991964862209813284820980156459429643588109298635769706490873890941734491359504001335861707777985619893203089956432378542986484746765490148530105707183827728702213217637810151904759707465878167541785153987427451952549992823411795922337370966889872360911549863044663036955095319986876496377464575931159314452023442686034082419076677040710359416721059191389695538534938473330593941371786833494856066219944633606210086401145136289866983486374660414610127070027416125512070580607203664421047568443930328880395598264374901737931871962708941640616739696888829376925176965548324903287952948584423701789748795457242275546815950169979829696179776149948544053905197521979370554177198411244043397753097570641066736899442831330882138433328823297653930439237784215764415175873994669235745989546635537371810644766114966136648450246782339078012662083166553957953547461135419191821449747904893119791417271330131306910293681724126153276672011959807822866754354489629001475512758800795086970357625241450079107947378285626308284466430630413680733681198493385850948534478091046955651096548061950615700212172704373571276728753195847388585778489474928179236167742229990505040688849750918582009529646431688105177213629123623734559929133464451143845007112923091918355537313588678875831958564374051670404405236555023065447894183682533143122428214763255331859539376713579573662477090528331222835524618935415976072918218402782797776429668335747890957687660181745201718485834962530810320879404618786856538315429963350477052222984887870844673551857100121137497874357743179698238334676780355658548818452129843783421714053426476157374605992590088841758041277846302816217388382900118685139936503410715646018039132430739751798910141355258105621463089885470354159353824902660793449726670560343097346)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30830530399284500837729454481379840,116242420226,101210493443,285332469561573088397005316,479948568225676996370371078,479958604479581744309408264,70457359891139638563532955323616924172,268405146651481279625531917,696982703006230821012279327862065770959376,3733781919438559667073520112146,25475914766627096899847914417197587,84567101974,301058836672297609680687639,2416735828444972180940004954648,114097164825,115168154138,3119720129029576518541408604700,2535602259293131190784249074205,2416686261896018090199500362271,3723877189608053071699988222496,27585315141253940271372237661835810,101209379363,2416735828444972180940004823588,276870283918123871910335013,3723878398533908688737902826024,116242879017,25475914766626949163759140548284970,3763492480676610742045980365357,3080101211478870072072065389102,28558900509164714133691705498047026,3783299521305122776637540635189,3783299521305122741453168022070,102283252279,3773352469772257303686535320120,3773352469772257303688145932857,680641837828544599656069614922436250604091,25475914764209097614608468057952829,85080734083956028483959120700346536516,3367345621852282965716307153477,301058540497565136473854538,3763492480381408725488492253772,2466271570988042082564615311949,3109780340941191465814249509454,3763604910925408868345191469647,22717170333585490824875045145940560,3763492480381300654490599133777,111947453010,162184964378319173067663356096038965843,2535602259293131225967816381012,3763492480381408776077034000981,374776154674522877107835479,67798417171261757632956485501488140891,295005647204103736680682077,3723878398533818651929728488032,114094019169,113020539490,4169536812676555550893413208675,302259497341767517918794340,241814238730091270764696165,109799772774,461828554846790343225610855,2416716485041508486718147039848,4169536812676645655884194386538,4169663750920776907672069608043,295005647150053978173772396,116241764973,295005647150034184015811182,3773395996563080669823899800177,696981373615926283982748220930853237166706,111949288051,374784861591768861665694325,454574557099129818909020792,3624823851101936661010415194745,374784271350003903954096763,3733733552221550857218802979455,489630011036498777707057794,3723878399124258614864468775559,3783299521305122770042350178952,70456386216624325530816945786311742092,232141207274246138462376589,454574999821002989960434319,37192743713720954688149,3793203040733890052314860622486,696981374102783361978372380764608531010200,116241961626,114096771739,28337117550869238256285,302267467254038449236808351,4576057476125528737,295011108088938300936131234,29856974733472189105270564448539299,20284846164662158320711406885868198,288967363785980987213877930,3773371812585659403318149386927,23041728536384761322409794609124016,3793203041324257920268679123633,16772098722737419833344466591986353492928369330,23909772878986988360371,32321614270791040504501,696981373615698460698393135481845781009079,33650680676175667401400,232139437269527187454071482,3763492480381300700669818606267,256314707179050564649095868,24339961177118137838722410328134333,696982703574187872805471228394173193687742,307094610216265481500693185,224887063195659512342090434,285338963446067922303619780,34240472037204135482054,3793203037191682791817545257673,3773395996563116707419159270090,3763492480676610709047746138827,301058836672403184003355340,3486301506421700763513728799437,470287197922664710911759055,3763492480381246595901639004880,459410703171527897864082130,10304702164986902995967419068748502,680637185043761743939122031412482794525399,304684728561435151883965144,33060384698677232177882,30507259758095331026126583596061403,2416724951802412891149093475038,374785156793719442012574432,3783299521305122770040470344417,2466254643221995685269370573538,28558900523671824005096054224491235,2515784337298990773607721865957,2377133843235266664079709704934,301058983453634264909746919,308312538371322039957983976,278084522940520851268702953,2377115705658155273135950140138,2218658173032152683010557219563,2387030109256474025168583267052,2466258271770738362762127217389,2515764992124405432545580159726,2218641246004390540363750707951,2278072040624667082946726859504,170161387157173929478240947597052220145,2387030107042468368978693591796,1687964714027935174759746394394301533065976,2466254643222374073399976661754,3763492480381408751883483222780,30108185147923100734205,32173968282603196322558,32174472685761461818111,34535655966782998516480,33945288098829181195009,34535439789602838221570,27451890065298370401027,34535655962384952005380,31584104809011551474437,29517529023204852634374,30107896891158669955847,31584104822205691007752,33945288085635041661705,295009336624982708357534474,2416744296976998188239629357835,406215605132538870822867724,360275537912893099765469965,340930363831959589640278798,442483380261475680100225807,336094069753274360757031696,319167042423477278177628945,355439244338615427194229522,423142632912737698656752403,423142632912737698654917396,423142632894712303955415829,423138205676134613663027990,165508926912646266161367912363954541335,308303831273901293110203160,272040779628476411782599449,253902021312832249476518682,406213243949297436000260891,324003336069786156507730716,162185370026511245363111953920644092710,1257898213499540007081870234407,1257898213499503969488221246248,3763491271455481050856539722537,3723878398533872686328894493482,3723878398533908730530352501547,3109856503562975099229216084780,20284846164662158320718004760449837,35049271596843900279592537636475694,236630168396478300677392952305434891055,67796956609947007405797159546214552368,10385831787687244639828752843969335,493256788495342665231176504,493257378863210619048629049,4278463442890525758129441542970,4120007120223468589941995541307,4090253029095270880087980479293,4090272371908672979719595070271,4090296556919147956344774660929,4090301392622498481251604566851,4090301396164705704361229620037,4209138803052015969734732485447,4209143638755366494641562391369,115168219978,4248692427096181505826641580876,4248709354123799555275068379982,4248735956100614165207198208848,4248740792394188442878695838546,4248752881947676631531862561620,4129867110352403048884752454486,113023030103,4169481191609535217681524429657,4169524719433412293938318611291,4288342778194333823703454946141,105504412510,105504936799,475112864947218479671546721,475123491568991181428036451,475121130313705348586345317,106578023270,107653665640,107654648681,484794307758040261008233323,484794898125908214825685869,108725506926,489619974782594029768020848,489630601404366731524510578,109799379827,109799576436,109799248757,109798921078,109798986615,109800100728,282920816586847326348252025,282920816586847324200768378,282920816586847320442671995,282920816586847328495735676,282920816586847322590155645,282920816586847323127026558,282920816586847330643219327,282920816586847320979542912,2317687329479453339226283119489,2317687330660261172313596105602,34536232493511633539971,30255578934535570723716,34682797512225863111557,4863953572553266056,28337333750042583896971,28337045488880106607502,28337333719256258319249,295010370147117766032331666,423138205676125801732084627,1267804147680352996499180032917,3723869934872273547237672063895,19797969280834683930489893802906522,2416677798529620899475105158044,295012731564541987458782109,19797969280834683930549271726265246,24795342688717003559843,295012731618624756815860644,2416750342639167902335458448293,3723878398533530386369204687782,3070237586602510439716138193831,232140618563834795087664041,2416744297419774115597834654634,3819512132756706220,2416735833167861145145346495405,2525695107773648276458404778926,2416739461273719756116578145200,4576066273292424114,3733781919733761615448401384371,162184964378319168934655794120283394999,18662045397050226498220725339427768,34240472021809630516154,37488252071820866032572,2317670402747001198388252251069,4288375420962657120933182346174,20447046011897116604632826269275072,1225164080801683048971092456887859493737410,30831778316589461103425851427263429,249912064592538741428264112508698923974,3763566225299181169420174005192,504140958497269177328210889,455783925712684010339963850,85080734133505068915752721102109676492,37192960029468036305870,19797810808792143628950065310077903,167502525477800362327216208234809529298,232141208373131048906036179,155537688445777277531608459808732091349,302267467019816075650634711,26861594155954623845337,2416735833167915194939288753114,3070244848421623515705372251100,3723878398533872701730917553117,2416739461273719753907621893088,696978715322273227600782983254887592301538,27156778182317086839780,1049896470536797712518548263912,2476164203885642158507327034345,2525624985795799388758018593772,162184639830051325739460439622682809325,2129510768264001333967905723374,222468326869541567297983472,308313128739189992433128434,2476109802223759500195002422259,169496610900009478621999877383841125364,308312391481982578569745397,1328619228024931396194344241227396399764470,3723878398533314149815147074551,295012141268764605508916216,26714110365535969743866,2337456890013122228009368130556,3733781919438559667073521161213,264782796933714012697236479]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8453163277383877151802330273387608057070339056171083337521132439675255291706281811550653665772903939244200838519027569264322144849957201510114205841915139937504988680767566033111552108778084901262582027416235918784216276658255845689330642242943623938291509651216448486420051834944185845219585157859305898178134896662697205675763079994078431437951896056184053592950316413240401554513793610038298679208175153324087693368981976194295353634924888517454295376369792577907969335574548516206395585605249412855797247232688031166143485412415801732501225357333208219351579286949868293635977897241212636305448770453908370679620965105656597387400413283459145720987710585758151052704256113030799028644080848162800334289167120574125567797263652369927137152343109013182324719628570879246057464621024833630183929235375810397059136696970951580036350542610004629038967328701691101566213457542548210305970263963273272403201818005647967446055772952881072180711215726050678803534966038850827725770013915936599837019083989149703351080643738327738651384850176669417978117055846310219122218363187165289757290113778939523990232123776155401612470041800136884460585519739967189682050302880364634866932354101703032451986172925455919686295276997939109467445814101324424996745584675903439783300485348657019107310389544667336953934449128290888024409889069611198234212365714353580659897857388544197236905024377705574190396503525175021234743711069579080384288319623228378704731674066205093202043507610566333213469295545069316921070825966515064010444070490521751991436795046741053966453535274657154246622111061191665300707632196446344188706974068263353336411900280708295999309990037008814923804013663254954513432309506752511801752494334233420435415312371965244888921763950701103160357501616066066783737528291456947341140271983960899723144715006317856511330243345558796287458665003141831229707255819274845824141381701860345762961323818934905408845849099114498141302074870574550429882951829614553663416073509736959946457497311583152490109057418487993239588065764538661340021101420005822518297275290785651558801318397074713382108551975462267539413929091862923759039225959435966360029897425543849149504297626611853958290777173572817796646438691030006132908661783778231384153365171998160619788310158168627109372532799650819367197802815122958213812205840657254268635517404835658571747418425758110810483416303772541986973137206536874075722982897350233118995938522960830649668663300817529279374447460326122839637912942941272359590465787234337969300837267918719098281198818342463800030087185009689845404244468617621043045256073282009255419684232171313905217672220938157078368601164348228271086847358007504827920895973504916179916601491799297610412809816694080265883440855531776763223755105894235276104123634265254256642175300699671560725211674326813714831785086981830537999391033001891160913557556689739550282774784916986096487390973628251200036409222222291987487843025101883725233158656463928008291639765786887941308467779396246570043216000560827991059341219068153161624072440687184999476953562649802326409443035997409055971329616365729884905637534976217449669515690893375425454134561486959270911348485959766941596285617688004505563900581333302473931620174236971603507093201482545220383019996459934441722975956759635059700651285694123079805192088286378484644004231617318753559693554060916176853286719361732594066364363849940705031557261927796611089943582875824825668612421100375316801979718662680449576218460307239689385900406931881455388917308970476755643385984970507547674069037878772638954265163995170381837824878831589612272628361230859898288733214772999857232555459558108598999725794676097955201218880584682269486221605475910327798904318422917917714169822227975434058585799300088552552487924652333567138260782765096113799043966048177773114194807809184747576924900856212698088483071799105117837148340016751625417600263091796359554765686306686534370845687210897406674821501173271800308747905200227882258848349729456944278974597269818550005679935943217700677879851644376589564290856192009761887524233998123322680999970127458314745004354432399219052325871464614478)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [308303831273901288814613504,2416739461273719729718365950977,1388516236492808279495573487582208608703492,2238410805652363463629657445381,295012731564508993519981574,19797979184356031357397783963898887,411048357058066173695497229,2198811229143595156785464644623,11107099725437737976175302757412215103877551123,1355849129268398187004860574906395698140189,308312391481967185406956574,19797929666752836502499743209002017,10081102089498557185378438078499934931316118563,218840368692951995351569445,2228558066273847025726294823974,82961168328381060406225802022406666109332215435674762870920237,3367337156862788462685952021550,285332469561559861776782383,2069153403604909313644324564816465576989744,14006153015856436930172827817199496164164572209,85080896402689045958799755536240186419,304684285551311819914482741,3763492480676610673863373526070,236611995357477056886497665548647240760,2387020430027524740010880537658,10304702164988673919436088834692157,2416745504574418062178744144958,2416730997464582686614689027135,3842681951956134581177951196224,3763492480381300674281539540037,3109856503120181183861853426758,309520579431788082558932040,2535592584787124932813792482377,2218658173474874540779586458698,28337567983399742739532,23041728506159402222755218484008013,34535493832798366831697,286549955535177423356171347,32616654085183168975956,3109858921414632362678089487445,3724005349912121789189585638487,309522645611320897482626139,170161873954818712630574986958452298844,2307797108824925572868450817121,1328619227943653168704001684171605659358306,18662045389798590186104371927848036,295011108088942715088802919,85080896432399607344587011642351162474,1393956766192847460917691109681748976342123,45677323562231731524274072920384882694458347557996,303476393019612087006139501,89162127026854294386366533410273445531619780727924,291386101481450518387627126,291386101679666081696846968,295012731672674566862410873,29856974723800044570495395249558650,2535592584787124932802786137211,2416724951802412882353000191100,19797969280834683930478898686628989,297428516934256610371114110,286549217611371284277499008,15578742729772703643040896451089541,2387033729982698209565729756294,298640689741153570307314823,295012731618624760842425481,1328619227943772032708437833741321119995019,2159214077718472558389831406732,35126023839124121130127,32764840562511371801745,297428959638095568348845204,2357267556533577324573147829397,309522645611320887280112790,167503093424890599386037849567758783640,11240887867063642683024573263847597223783634080,295012878904311796973835426,309522645467170511610942627,309522645467163914541175972,309522645683378491520423077,3109856503562993133419739550886,3783299521305176813237878625447,28042438110221288936617,3549179592655148203,227305653569584767202825389,1372180688714170281162906493997685132104879,1328622551013761494998710803400496244593840,272040040677724198036313265,1361289658887129440048280389664088835232949,2535592586705766480255890494646,11419370053896001051979111204696532886497531067,309522645467177111901934780,17363723556928272343851301574022333,14929656121781454110424799922885824,10884048717309547152757962546126934284653565121,33208084954392925541571,3763492480381156550297638573252,67797605706495997293460516603259196614,37192905966481298560200,3783299521305176784648696468681,206045917742718942024021449646495732938,19230042004891513066336222298772683,2416720116099134423836301366476,2416744297419774106801741632717,2297859734160186512993977930958,2436561009897618968197820126416,1361285005047542413680798311528592954102993,309518217906306064357266643,461828554846816746537981141,304684728399169200084915417,9367738265731277411833979673708073549715410738048250156252,2297896001934774965064701187293,2287990063768852693607158781150,34481304692310739782954165007095008,301058541308287839143498978,280496766211043776005379300,34093618750726335108329,10304702164990592849198520632841455,3892234614885201898028365321457,170161387157184804940532860442506171636,4143813095423579381,273244834714925284021343478,2218658173032098639815028774135,37634727000958949561593,3763488853161210035830299432187,257529537037775644066321661,555407955725550533873889756378362844353791,3070244848864273304883368334592,2278081712621519810338830161160,73112570400034631188710815706995168522,2466267943767591090154230519052,1393949454384046702459657943529086190097677,20203587747835531791125457663956238,20365421138231644363140675460994320,74445774203715787254945616538280203537,309520579431849648767407378,23909772878988867474707,2387033729982806295956517426453,696982703330798934589699265315005591983382,374785156793719442013099288,303470489268775985860318490,1383073708244919693518825412260563230987549,24339485792427016597706669793252639,10142413177601617588666006243120419,20203587747838631258496190958802212,309520579431796873013663014,34535439789602838320423,2822654423304230979103673423144,30506011840789780536712617361970474,2832594202537151925979143673131,2377133843235320707275238151468,164844068971187020420519226543053641007,2337456890013122232409830593841,577178715886279451109385750502753301632307,19797493857452180447155474391045431,276871169560019785146930488,512603439234571581551154489,33507352820396630084758815147398458,696981374102783336583550101968689448752443,422248705955135,229723357652873638582654277,3070233959825051595825124316486,1901671769201714720458137408840,2476109802076023400422259135817,2535609513438380704522493203786,2387032521352242679496432883020,2535609513438380717724418381134,1355848464654430051048671358871071753246033,2535609513438380717715827430738,2535609512847994848568916415827,2535602259293131225964594632020,262368634679266714182948181,301058097577487400984384855,116986019511631773278714811225905173849,23041778062448813709110373809427802,1546370692859968414305841819409177891181915,23041728506159402168703226862933341,342142536692963524563440991,1546370692859918862853756888927043240727904,2535592584787124941598610724194,2535592584787088910602568504675,23041728536384761556596974963692900,9087618902005669670419954672145766,170161387176995472346287572750774048105,20771653705703804221266155504932207,302264220284781517201020272,90989450219105611911955673714253939524076925097331,2228552017806835285576793920885,20203587757510628111223583062103414,11419337390112333488414812112410052378149000567,2476144861367676229619079419256,272040631477986096472167804,2466258269556732706572237542782,1355847134777367402312426716033638109025665,91545703810,35049241881443712377145271124759939,615300976753017211059428764651775691265413,493671858133208324219337674613453370904007656660679965088390714762,285334093019179959473771915,3070166259093691409269766526352,374785747035484401603122577,30830500685096632955841576960923026,1252388663997044768903163283301146961122708,295005647204103770776638869,295010370201167567222085014,17688162846152130068757161623688600,74445774203715786664649797383481398682,301058540515579529613907355,170161387157173927707353516520935265694,309521760131528181208061343,284125314881608709078586784,550804898609266247932789832295062168526313796029453734,2416686261453080059648357832103,2416730997464582618444968105384,3723878398533872664338930374058,34805427028982903952681496392340907,67797524626382444011397843746247808429,3367337155682124784364033807791,2476171464524974367268951987632,3070196483124643542324197758386,291385954213784485354706356,34978125583382422361525,93546855033419251532023809677952822205958458447290,1328614575402279006254626475759527662720443,33507511276721658901699567054591420,2535602259293131190783443768765,256319134469677043489347006,33060384707474399073728,30831481242412103922122629107848641,2535609513438380711118757664194,1260165177169609706096111527340017896493736958324053444,30505982130228099259251362005554629,10304058361208794047365393947497929,2060175245436675758910058468810,11374741344232818468497021371759804547459978701,2268149173217337386396398392782,4090256657200949340478120760785,243021246520722781740602835,308312391481989175639512532,2047364698541441415172483304642159219185110,4090301392622498481252409873879,30506011840789780536712614140745176,3109856503120181183866148918745,34481304688683962324103680413308378,10385831803404314033131170755810792,253908023169185270478725872963636598250,10304702158946406833337084407158251,299841940742280050640721388,411053226980487224038823407,23123185018779166221138430469641719,22717170333585490806856248589948412,34156845574283226654767691946825214,30911660037698959386936131741062655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 67887300614272474397231592815079118971208978456334050175318381125979686564439966179459372721633295999918363451235176292627110825525647551595013884553537848920932862697673909647095177371518886398055440511452352337667597818488238120695972984269406004214397130486058583233715663720395299822766966205307648194297215967173659406628304790479187320985991693966824219268855947387639880547401097219028578164595840368025724556776637342788506720090784088705565448333235559232874725143014208683323802373862293348939726035427039142408074490393692023059890571585959707561448965203886427925919533345949249204045637083625209685154126217932923333223574606438174684887554386411297299266960693539689671475452008649051410100883799120057593604670353887641089312441187360702837372866859875373313976822652153050555016706256449998007546739133210569957004688936777588724207860987706665009840434097150545309734290968060395026679926946806482394773647847164147703306711104304166654688943330553912327771230746193544111640365902836354706543392084345101723516386459769676877611484188492647854074864392768561724762475528749756730371437219951572557671260079842193909850995017151618812536007496028974287471434666855942960140774427494578040819077173170183698118042430774354045844004930076746695416744998821686450537004109083043122779243599815107193659326011494993134571691283321427306626255611842342611412135795825716199519760355810322905914910409594488578804837729107713033513709044989550779235342071778504461141772442385543035267739361319129669882540760256340685098006465363875879946643177893720922361806991689575763454358265494311369407642204900368260651686272660651573316328436618567891032462196996904785065661110468728035254813686981681595108404257130396789521039304859598112955852124520212861544982643348600351789364643483098208400994054113427408355431932801268342891383460709467611975418516563335336820043517071261487485159733705435455181240384500138894447069661192852356175491057943174228941425559835398068654941718525972175393558449992728332266896436651270433680756535105513643477732164506731020255569360381954389606467016343338026560340136081868872362734482358312191444273829621327429355000280576254410653078984962809175334451090629464471225674035893719401391955357995643916990529236641128374326717703991806788798598054439875490603130917309742924029863106196888145008776957532319429898672687912252709274542115689950045309404159805555827302175067463432631271804492780417769518876555248954192216589460867032976580023613391228027268508071342631603355648469041467885183850854287298323512530371742373939946659926297223066780920640120663205679710762545046837348558488654059276598608307520646699822134157040655628014553577174782828417762118350563420396881494918295940397817344050612232667839324807277398747956851737039476214870080068291785323941661904377016084158417371514658319685021729245927843367561255250349182667739301232451755919793561639020665473243739993289862940904784504674963463776050432579046853948213609253215727110093662490946703773576707170446924898990511428270506386981409073742900698870434586445913193461996411811355307424980540370319015621682826797551400296348074829642475508927178825080470292109548391133681285332503789452639621201784233752815703280517107926389009255681780807303093923969162655263073639980848287569064395565039187480842744213226049075069814432845991583750233486790083568317623695000043016880068645914489336693996563218321386851670637912850535591930559000078201816379425458323560159075681704271071501111512323527539244947577830293522229141671974811641720442255735964182088687229971772014853126562083487686514644901482558731411058006419093212049906416747917779290234814834926690518877273404808320900665323308606963518068811048805860702559835634028713014181275468625198100637315571992388950165660354197137462484904348368913869075487896627987396460716948079694)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [85080734133492976262689068722957358593,3723878398533818590357076350469,696981374102545647263994027898650896242199,1372183347169914212205417025366889337886232,295011697808224143180666404,2416735828444972180931950581285,273244834714931881091110438,2416735828444918111349485737515,2416686261896018109989367485996,5709682301696517132684382637595283649372755506,37192960029470452225588,1393962083591568830285749788748840825787957,304682366567314857698268727,304685908918776304995669562,1393949454384026880911919542069137707636283,307104350277216629134726717,307104351286161486278301246,232137076789023220387845697,680645826161727554313344410589044968658499,281713661888850952840025669,29518339688731844580934,51652612997558112589383,37635645810052944598600,295009336624976106724365898,35569556421802632582731,1901671767873459075158502282828,442483380261466868974720589,459410703171512495842432590,308303831273890294772241999,454574999820961199659193936,379621155166037737070302801,295004614078322860752016978,165508926912646263062116769397750109779,295013469560445300578031189,272040041236183747312162390,309522645611327484350404183,309522645521233511772427864,291384329711228145885451867,170161387157184808039730048183507621471,499298908349725261288805984,264782796915679820830971489,454574999820965605759784546,411053227052551430178739813,3109852876490368361153159927398,4209143639198070324804252407399,170161873845860643408418250540420437611,3723869935610413561351290263148,162181394238419629127263435800323298925,1109328479248702872074074789486,3367348035571725408464978876015,3783298311641415384663353431664,4248756508725117450018513262193,3723878398533908750318340183666,3723874771756359772857562863219,3763488853161210071018967537268,8600633083084024112648552952436341,10142403270453049909069244167624310,10304702164991478743359784409110135,10304672454430092956103678298134136,9087618921352024811390322480584313,1388518230010332960713868485348841427572346,85080896432395979681468193672747456124,252582202588480234453816423091140695677,206050379892671439265848464571390039678,85080734083947566003203784101304637055,70456386216586847059251190246918002304,249922448552422045979533735536020297345,10883787348546303590820378558266114697666926210,128617809089700860333219428829049656055407378110090,124232813523199499542396869181042300533244967458443,23041728506159402204740819974919820,2476109802076023411418449385101,295005056854243619468121742,211586961295173613380834959,276871612173769171545462416,276871612173775768615229073,165508683404853716621960308806498915986,2060175245436675725923904263827,226095842306254599969642132,2416685052527422594399930554005,2139417916241367092773257385623,2416735833167915199338140571290,31584104833201075885728,1687928160582549803537793932736770232489635,9902576341868581983547284680124854869113706178,284121477454383237738665686,1355847131207257254439991392606333849048791,275663423323072194105743067,696982703574088819461061451322748981090028,2416730997464690779602815686381,19960119602011345662320643168802669,297428959638095568348944247,766336932069202422001579289289468467192685357230200703,3070244840157428127491186431872,2228535090779487476296339363713,927965128758554053046877837863546392833130854178592643,10259567954076958505642082991887990240126703494,374784418923954293264586633,430393531643407235837728651,19797890041790804217986280237176718,1822460533715320677875035838351,156867889997223168684656622728185386897,374785747035486605189781400,461828554846755158048348058,1822466577016127052733388953499,144236816255699510408233278015553935262,2525695107773648283055474546591,680641838234351290371258073467804696745888,25975898278440523241378,1842265156787323341012868405155,36602663981590121453477,3763488851832612035582506211239,309522645611292308568741800,3763492480381246611295070230441,3763488851832612105955277445034,232139437521728770345244587,15578683297769009288208008463947693,379621450331966117467985838,2387025266911683102404143880111,295005647258153567937763248,37272306354354142867972021413906551431710042625970,2387033729982698209564119111603,295005647204103773192558517,299841940742280050640721846,206050461398655715811387715161016571832,1230603282409491843918266367004386586007481,1372180684819442497272825114518492808091584,23041411559657060924858603296430017,309522645665377289028507586,10526997206099347379422238043349551516364052421,170161387157154581795042529897510606792,19960089892662723320120210279307211,2535592584787088904016773519309,84416120086088964778120943507185506255,90989450219096306017752482955785103292149744539601,170161387157150955017583686009986488277,423142632894712304760723414,1355848464654430051051770826274790396925911,302267762492004617427720152,2297839181240535336186712070105,19797771191084109182061381291382748,10385851605610567035968202602878942,11106936363313404809835059997832906029133731810,304684285785520993186748387,2416716485631804297076852037604,2030447760270347919835995936744,83492837353,2525699947904541684425098729450,30586745259802338931347782088923115,1393966071762472687780312526587237726492652,1393962083591539113683277092744849531082735,30830500685095895032000235791357936,2535602258997929242405341272050,309522645521213707139389427,3763488853161210035821708482548,2535592584787124807454432335861,170161387157184804940478817246977726454,2535602259293131190792571590647,1393962083591657961968578336128633562732537,1355847134209301477086922555155767606908922,1257898213499792219662293145596,459410260377623521054332926,1143522737516025074686765096888192571986740062317189119]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2898362630004967388619202053004843202480312058898861493135981029369989833777647721958117694372576097554817437303406781644115185526486129509204153173281044095711786353134225588698494603568360282071854919930361336948636391921011194780210105772553857640303858722645076470004286140370874755557232757603340604931511378200288333069772261898386719237647450430884319056274784647878209959841034193719009002999497352575515222264402660374546884992131625621997169987702045653927364027682033423822745541320077460998848888319195717053185625637505577340720065491720624592990554603532586243350244641172699618328172200628162891545604133409476868616756238711743381506811823085264915102398019890529063177707972938301356231397520369815615973660166285042135702057901492652569074831662182409507262421819397053182889804486066445679272352837044829409472961525517958956545929878003670412378412549410150013140245296475182009981813995536741072582695381875997372502812264503435745584484748895613383624148857818189086964411467021325309709910811852374958870330106616800733936364279078464590357043111535472500619473142830250879050174274249439282250953523348463232682832131418944344940025953785414727540210446594762861910723625690857990328664358774030739396640838624536780027187660195565970217228893470873716038532672575600892076063841209984485649525617656940901271539946464502428068687470089362669744705754530093935294612443563440504468133413093285131368268183269831106736807142092102554797382318952647945707892596664450802806280729906651149292207640526650646865970398378992048518867096508397977930019631118524822263284452218551197732075261073078076089304502445638687287646428213920377418458718420245079368813565225027040819339006340148950889797708047465731918426098773013891730089289616570445215958600066114430887899653730399167374605931803797381888998984391429815233515655829865526296929000242049596893822445119040991021109612759137287376085368799644664458799498179150508365989349825031945981465328554265195477608233443542014460283972721215317328328266989408758600512112580308486803312947664732626087635151869847342340334694077163876856706591967394266622213997771098943927735302250181724709131960734155996782198824031528689165106442224014480967158485196280303178977153027266514340725000615092039621980978359958448280874539418250505935909207731134257206329196003640961195190860254929151332172865702204751119243905901687654159382659534353044433016029756694342547268927339539250618183957346434748876266132355348436882206676416643393911655024911806910937578685524202707354231248067855462942526378634315269311966525550134226968375658337846409751019094238677468174053264394029673270270193569959794494976103689130080761275298359781561432584857643098138461286638415193723097528566982077652997953691531980979814951248251023931340681979203826673361803072206603817298846689615141315535887463124010808035025091224964922584494942288238226873096397823069207472584970656449647218811516035807856863110170047545066149326614294415877028032101400803375092281304544213962683723113126189311984737639968489071599393776851741659232879512031882627855404408904837918107012775768780983008100522763253439795268573987946480455383968217083126798880300006043856166051245408623185214560922836323215854363338197991557075438978259190241706318582521018610850725175625669448955625727866414221381542947054925416247283964005798634655008534551907074781609020371016577579176414879476425189047333067473133986371415513442337707963216665918677996805999780404222726807613598989443912064425422050065230379507105270313012041)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [76740610311775209225770364081886170601430213737395414565132289,2416735827854622320786284353538,162184639830051325739460424228714715139,2347411190672353560825658611717,2693850619857224027070871640071,4090275999424091667344141686794,253902021709162212166834187,291385953727318742602651661,29856974723799454220641849069541391,1916655063575693999298098441904903649040401,10304583310648117730904779124873235,139579116047406914187329197901857014482057622165524,3109815400085126236027799640086,10304058361208794047365393947596823,374793864827864733374978073,493255903213783105795987482,16632625756962519112487580998899739,1101584942323214181523537684550316764228653585261008927,8564063334952213800136677870360157295491618850,33183923690242615170442493933328421,3783299521305122741461758973991,19148912316906225125729595191334954,295010370147117773816502323,2535592586705838537842411214901,128627310138254399668458335252754284172585120602166,272036646512856604085065786,4120007120223468589942800848955,1109328481019049873395005069372,1045415228786829455761797949068030960080957,1045415228137732917650324074786775141324862,82962884726381081770431831518869366339717467523895843103053888,3892315606715947087957032310849,3852701525458814919160260335682,4040868417629307667988055332932,3922026173857911161597739407429,3971543775429326372593704376390,4011157856686458541390476351559,3852701531657929866203388450888,3892315612915062035000160426057,4050771931744475763144120211530,3931929687973079256753804286027,1260188561508044655911585185355918483312165798616963151,31885849523972140216861078991050832,8564041564191484836883591034997231456145348689,1045417887567339584087673761923824240171090,127614975214273275823576868114226681939,15577999904083731588509743625508948,1053660842088895054864968653201357962073222691227375701,1045417888541014099398050326985730058033238,1045415228705749342203498732358870035994711,4044307957438538487271718864055841860886604652910387913690598044997720,8564166793420803048093654938728425091928103001,1017742977359196276095158683247372732075721683496015962,574723100131062676027248107208826841140151016480708699,2773165830933891100104580143196,1350402613336522240233946066489203585357919,295009779797226828402890849,1901694739825431200318865021026,28558900526089675608294316799989865,19797493857452180357076884233918575,165508845783010271029999256279255357553,8564177683784798918624673400602329491743905907,3723877189607782855722345994356,430406665797251917004544117,628653450878857575508668128773229682174171443257155610366502443134,183777976978065778931406975,295005647258153567938287744,3367337155829698736953710188674,2208736510122649265711853344900,2416686261453080059648357341318,308312981921908126154987655,2337458099824367543779434043531,1388479678179248478311899987806571508799628,1916702915783829464412121803398435084114062,11419293828651806498887438184488104367858129042,15578643707869219522916650452949139,30505942512520507732433790361704596,156864482255269084122517870610877520025,160190229562411927566091950120687900826,1045435833118917572008785179323318269057179,18778556076391215264686376069764473554382624925,5709682301696517112872505862614483629014390955,2416686261453242200233012402348,2436557382677474330519436302509,2515719046891646965199987906734,5082265909347024374152627209138324537634472522453344726145255182899377,2416686261453242209030447601842,229719372759788563813341363,229719372543494804548065461,253898125888145605391393394132514773175,8564177691761140488618896877114587521797527736,1822460534305670535827316447417,664292329748109851069134687919590429300922,2466271563903627561579649996988,1355847134777000967226866068661599360522435,642511599809138600658772494793726065514692,411052931922660649335396549,1045389970696165077883289251254232043100359,232140618005263095088978120,2416724952245188803124070226121,93179293895132160626718479814010880288347396249814,1822439979614915722181572040919,4040782583748739252703300098265,19797969284462788672172973074323674,162184315222353895374032518914072778974,3549170796561995999,2535609509748563508813944887521,2085376634133427448864734889298414429509873,90989450219105611668408276756782292017615099402482,705960024374928857476863764018101280257618022950201321941610207478,3070215825937757376390993778936,307607415238895803786696540796118208073830897204123077579794092416649469827325,513810151120622790387407102,29856974723800339790458168908749055,274490611761449387114373338842778409219,424344179097800378008344837,20643184194658585952563981906734751869258045734026904667473997741032299329453746755846,31879288760580645820680,301055736538374353212119306,1017742977359174497359061725482584700300035361186453773,1045415227001660459301078317927423170189583,1045421208527641491422506385059194431740176,85080734143412214383964900943617300756,309522645611279106643564823,10884048715980237878780615327008848269375707416,1388479678179248478313523301285057949341990,276870284008211258962712873,766340952046372989552830845024462783235170450043574574,89162127081310108702762817161883092025619064559922,763343777206766603599601271505574038884195854503123251,31436620943808122165557,302264663042668083249223990,8564166801397063637015568182740064318328609079,85080734143412216745436372754591619388,10385831803401509659648809564412225,3289501871039029210202352043270120067167728517615087507846365191248249,89162127075840997436689055373033738306332533987714,83086648750906405033273772788488640899,28162414603367395768554965579220783534647611603873356630223820635635620351]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 32823823418190280149178465731413368505971130544883127966077176099790114243964714218199909400349000466005678690056063510766298066905780703006996740219904193612949033279918989568553750616133386909523217786826391586104880929975952728898146317420549985547632396949261899118586705416920027700398264351747197768772626632561274823366910406787366664844956868304460145952513840809978949885188166030026085257298766423804438758699157589467253313568961447980966152848775139707102062154671623009481412554480613947933445371329702113241117551116557305829962087209161675484911283855172837730709390476389055084860353564532031148135386862459262920726710409905266230771595673497231894516764398468643403305638863161288607522850668668461762052745252465888309056725718060913709491735027903537573021908955374865316056501251310129796544078896219652189633532407805512809478103430465067358856207970714510585161720253122021481007809281951563209708484310036785430151078111305278743839106067627274582561744288810433712739510161215867912061893605364504677725683339796625056566008844858251015350957440241758081693009723934786641796904130694436108283937319324673005365857225573979954239026292423600503652337950699011108558868438945902818529110530925571128291669334172958805678065419234087678051267429467176609290259262338546945413012885812793770589628492730095465561479146661152899984622683358729660071157468404390082256497856143092761285119522248631870883796945140808439221825814996735318465850289431779004496598354952920215693846988041516687432898179589313512239485469140635334920468907974113605228857069889582288417100123581649866668062619281026234156954763892859862322187928899135314130057662847477289999578132993210103733886283178082113825408343228151325611967031285587922149938865654696682669626475806698629318078715420786776223466551484681760611640289903231417886468770487239211264746017684656170500882936267413424981860773464470724660615272866087955180691251241356182697826028275430948444277950328487453782539479023714429293120129058025837086252795711485361921383223862921240400290097286877742068725817183997751456460975630257820761651358647063784396821130448274402531808282892369546553098194894757428056088209889049001913796763199662443780047203994156383511147059828309893784325519221991253560477884122560171521801802209669348368699717539045637702681596880504108767454688223196681107522143946645804016533680712735575170117899678850049637775190537636402463624592530183940035417530233728535595610441736084249378434016372511995428726437429221665982427348022163710737522647495480066859058469027770704532337136156728373102413178411095259193547450719897911404524535558475820702479957672862987159126263765011008789221683423830255121989566236259349271572778496363151992787017689896165060403176056707771582431875321992235418020149143869999645969457408989251252319258921304350239246602210177221495188768723930426167329959052716231467835457696304256697050440038863734508300445704602697096275928992132462340484061528052010033066039607622352611518759642826820303019763405496435386943510850058792221071225897131201125040235486722005723437879408195080783217776055066059112144797671138751058585661416149224571613894714023375668775611884076345102599896399230051550958952715062418119587068535735528643597178264333467825937553011675106035119481000860901717814718355701764380102452867615214703732940235883144)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3763492480381300654490329717252,2278081712621898198469436250629,1328619227943653189255740617620301629364743,2416677798529620899475105618441,19797969280834683930516286376942102,1881881656486534715200091134488,1822452069906183584194627410457,625340749179686109500200990801699879398014705793081931452575029842,1176143480895935566807614193949356958161502,25561298513921141591226034499226345599519724564224961752010604247433493861637636168311,1045469734842942948971585672382090871577387,295009336552918512686439214,295004613916182279050861359,11374425522979302758621437750757338604854319921,170161873984536520929226874082383895346,7700020933047210713162950327509996708991007496193613306693,20689959498930699710053617974123335,2297839180797813474023931681608,9024079130194548228000677892105198596098699091632443661134,11106816578602444160995754864922449938718137171,16414736981689524947233096101202041478446586710,1499435547025591410196301723831966256411745775831537775339974243907063632805967171374678940534,229721734285345357396646776,5983581026658737664371755971057958044117610245361900723066,3451292827681930776451383499920006171197907281225894823083161758374910,1328589981601133601808475706467647651585023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15681088256444862223998287295575011023691890755443102776576486806068855156606994272198165799555908994902588339347257476442605292640932762327973437648766019493673599380407974870889784000557584907112404039306906205093429908210204989228411555538836600718026556944096946348525785576876531443707885284269245232216076059123944595069556654203338463969025593155081421190341959192660076537702862899067156100998913449743949211271357180647352815177316937145920596702256511567108126495017462191360942054807206005467814346097201800997335404604040422350905171939116428494431226347990298305410298783324991634539164237111568520512718780807511904823487658948582793365672864851311909386714999635928333364618743519832802083152200599545309652667307575563457020690673730509554077551486450384830520309433351887042759380343722029335195581627718072015030271592408524590448124747553907952889456252144928212535295398022276467265167787423277575314564325734792025796556188637989945071054213773641417390966742532907120260337305577674661688687546281796607838560437068714465588751133207030761540243156277128476850686059114939094459982294187384389788034847788522360712495676217996723575463424182666544648945680549912031262447321333018660581416525918010629126101097898566745940719518397457554581547202988454062349069450236755482384743562924108592698969617430793752823483386244631988991655899166926004544077406715344180733100226307731853398895064351872956854863002642565586079261001957891909903617703634958328435273800508448862877173730934056069190871477248886041299270295425903480250416542575367334184359272903622622788823040517859268508530105969499653645676496451676618870830347464047452439060424885191252200762439583690061645925963220988062275545664874378823752271434099005447278460167089193368788626718941881104272376598463447989808273758203475028151881420795944220453530204301655453143010181430753342721368732365745375429328260751070123766354601390881274900732391693317582050445154308496276871891299215482114101958259666477605363094692140167093041911403796396840015819275540802889311217107357290246995350850672158845601222685180526395981449361155011241283041438500598951401159064788975508871227584446651867591093320957088949448772295418205094767306724945979218677299411914468702209398252858845483841297910884928115021723973488710715497713676973992655230662280328005527355979944239793701086922442005934825731285452452576467729407926461976706599960305261276785221408493963868214616856443937637515583764615556793463921552188387578087587306761500145644449785265704472849773148148373143104002097251023743710132377800252297199405723282234142401345177675570182200411925009900741153339940717768260259462517063739647753288572114044503921176275600006718841345646251980435312027125520582735518877335192489325180794105638613477316780176512609400744398613909335698093749310616439016216522221421309)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20203696656335253334610537183452162,9024387426292149115675112204876121785485342576423749032964,4708209471101480019086526886140016498650202777024079272979,745385576194891382080589895206032121399958102891043862,579274657343784501690655370805927760746330578144090486994442525724,460776632242726119232105714733325327461847448583449356086278921250,170161387157165462127365018364554517542,20689959498928633422456391489887271,20689959490466152685153987266944041,1393966071681323219350173088960589762403373,1822452069758609631605758139438,162183098000440417124711200774919560239,162181394198801920649698343957597002800,504140220032987095787772978,455783187248401928799525939,3763492480381408787072150281268,1045473720985308705425324419182185467092025,170161387157173925936321952673954929723,16771679490208831863001073639995902739199499447,162183098129191016913669207881129598196,653399306484882023295001990457479509122303,927965128758548607199779097153650015034580146392374588,2248670961509874850176664857702510758206793,84416120086088964778571294673829010762,29856974723800339790466972788235596,307104350277216626987244878,3525789856442185970490910317903,9220421119245622115292469123201756593450967826067097197905,6277856099698006213422473530113731663804247796478517353812,162183098000445252827989659291618385239,1901694739825431200315106925912,502931884887518183662230876,10437957563500938634875379638372744106080214366,165508683444502856727591151859572677985,1355812569981144064679698653968166708845923,5783224519679417200450467865633304893747914277865176228839613675019620,1355848464654251741742652527093066707770725,85080734143368687593267697174912048487,259945322245334287285591400,85080734143368687593267697176254225769,30992789678531565876379096182627690,1252380688629317647415782918499366594420076,2773248046891636002858721353072,127614975214273276266298725883255922033,3783299521305122723869572930931,139218781199998666204364634943507388860629687999866,22716853391916786698027702912458107,2416716485041508486718146387324,4708200486886075263484637953751858980217136806171339070848,421299791206191951349569717827379154098564613113121673225956138375,10304702164988673883398495185706377,1328622551581698628519324663805382826139019,307100217017585012958993805,2535592584787088897419703754126,295009337021345646195940751,345608984004390707769993869139021970602649331883597951386086638239058441215389,12668108295968988088837211025885635939469499806,113643171509142219110277839052730349401980532432294,459410260377588336681721255,10526997207429467880465131249464035163890523562,2763314297086795224292159135147,1125519959678420549609092317427154372919569816514993581,1897355630921233246686293723962558852130478735426133165241611553086666183209098675,28272802080310663561822628491806139598426405405803500574846003713978998200,51427927425560150422240334657990192895973748152456247076724157,1047651147267003728178096818280854999781175015177428415,766335836433770508550339048881789520015656650054573508,16530282385046878002631,25475944474770040463735069931806152,11419370059878176119613181467311943600345980361,5983584028218662007572758268720546567684484707125618023884,85080896432356078045114555475004661200,11419370053895838891744743116588074535072308693,170161873905281762045039304871274847705,1125519959678420549609092000493950363319481901222993370,8544987157371841092180816566206100582699906605027820017394095570974316905534751375621261250960892,618760940220561775767096964425675997270046054079725391444901142015]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10082724999044113806831779560690696607619491416076213774539635223421419007008455964112234381897506410639321489075766836300307994721012560419171158679659903862673090323895309482855957624515414012114339396670980964340768617287238584460773970516180014785369145130728225312454238106389359277803540582375798279078408521643163949691723732191548276302303275562409374278653156599287806037595850173765350373343468834721999286848614932307180783273580714375309985919858793131796148580981925474043818021572545966340048756497766801808275033336732369816826083182356986512647592880650468050935887192397215293295825904076478829277089133392770963234444378866982957596504719711685065056462534314687560652314567785532732289104830190728801968493792913203496037424518820260802201371848569197218820172230912282002108850412910554378889952516217272688272896831005776920705555959573357212115606308063554873886384656745369150804711849575062548759510261806911660287073915322733554736323024357136497731120211935388431026110709185180238009996887806358380368690232254759299624682750832534735564019316683294341881191978235071058881771663308708151215722503873486106265301067575272131802497544041239595812653750613863260341020644906046830935242929077071752037271618104935132544518377521393287680585979671987318514190500495083870118425864026142145967265753108765265431997529057733280158635374716131825652843850172804034542489641859030451480607764817776405231130795759357378452767368475518387232612329470138719443449493936628972334670731860347165897641818739920405635835049519285835426622278981447513813845043300056201745401047942030211902431236933102250456345440940280197591977229402415079564911152573162044352779832584249844426415462301820546678242801371249842018217772043404935713659449412390278693786296565581074870847853104834891861471806577849710257246013793561801535323796091823262864864127597675711579945989793753868731827949628647313169449119189846859241956324704374942527003820655635321448876042934824401221305157866069774374235286175597057624789981080307408063628837621400985409592528063845027888756457382206238539561011361574219746095193454137342244979310641049855428952544947657382661903231024664415263524568273820162964064042035196562854705366128125735971181453822568139350401456777494285186008054659873816124879345698212526820234401284352409061159666873770086080980387331339017562805402477115600652238381037645860028491286442286465958860956108438908596250452604844336396170433024394387015085284279625590053673961316977829991372302809309144214119731320536829921791536130838247480167195888167044421755088113397989030888800764808911292062743563080496770514180750482046663207937585857876669307881633869475463748972517597038091490508517124439968067817735460323562554388674496961593276853030329454352704319292715942895903887718619115050338933926866108259895703495197850743882636167907674424274334964021398261833428114011841654238647144329861760236181080337979762283694832131140490368446943912023166208372508183720670257116260565883772264296049399574518026450152726976360017731361796382465333741444495248796650611779407689601304867038666688809)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [75532341383414858417908736125475374394119820787880729468771843,41524357315117503939968749747685561731320307809095003773670662471001349657,421300393734392788257023668698137987524478991180165883603059744293,231612340848789254014415481583295811959074197812633929800798054728092377685632,1897365583129293518015523336045289869679569648617396051769902066634387539259989651,1125473186451626883978036085197965059662990455236402845,280455170012048092291210907096286087656578205277628030794159781891156004249277,618772793472571689475932015966715171001461451925697775195465653957,1901680232715595818169282862790,1897365582687473839631455453618864901687406587353710860296659017940958972709085023,9220256516530133904532998347753951057823971447935562948474,1419777488055688130369203635384930764930524831715498368834518618703287294295304766442407976526833664830653603684805107576029154385919]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 345860649365870078359428862030233756436548264377366288762197946529761890865984459504391203048978553412549866542671690612371385736185680908415283273364955531681794671978501949933637191712989216419868467116173576647810148265381630690017751454432243505679736304961556837624457542552069299378684422866681632513068153605687535765931898235505062666832976016263610175437360678491149108699046809590589584040048081536367747758391272893929593669563611467802498108404719668183255160289744614591716858646710460613078680025886027253285281245361167910671659657159759345628092955355605841839969982772950897220614443700785643054832695964865075926289366670557015265263107454179838416592195071287701387258870739171597936556467302419924852810632923956995992156873187683297689038081847425587442484771644570292253804762673936219767374014091739615241026379402307147772463648530165176089799013599282942241640115911994780147590709866732639626607474306412027332663751011519656285090062180579989541138748403983856737347828897461848022768639145700245192160984929409177709153433310176774374843967612349512306848460484145716676893262624684377429815049693800199008401385862312764788902478764399663480562591934586821961254425923413704621060793038565930751587196382405850864536546782358335572654844861425284810698320631277918680065823045792371575577063438774563897768918965944299661310764955356474123736508024281456023599808066747209564844916227004419327267451556363417715941158016145692007619572410503619784342394468026333791477479925417289037557259013087738034432026542558806367950143412417782490821198926234030301645881998217884966142486666665547692606416594454239965154942624234393499969060341089715754709368360510638101847582510265978732425278757708863306183456722199107969501099829930433081204048025352851402118200418657608946257079943907156421409110483001330247199418105762381207061801766205064639684321551137449978372078924412261360144387470600997315595513108143121491798092538559940190484358551310685210926555804782321869907530975449742402300322825035307750352969099131842404137715207892434832139876259385130297985759012876816759129671616372718995624515833620156571204006634942178932163978809295611267467637128548406425619226338154722066980900291584450652408670350504532109666123270286947303135490624369011463050957222065548470048102074446802407989276794831434742064966231599295272854750019818396343186557919086809130609957420719611605234112223911776580981505918927550923807160986936667228502845995352016272487328281038365946922745570324509852157251082946786711418639571606021268123525894254840324820364466141953763922589248513199571044151826313766924343930627870764653229769439515407778597032926741902320030721196152708934975362885037871812361401703575348607804086532998564336389073)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535609512109836822241314643984,11419370053894946277541993860207027104197386274,309522645521220304209158238,170161630585714130017548000212505600150,315962589128772857163445345097434573428203766727994342968079360173,162181394238416000578664939465803309232,1393962083591568836330378670614020213448936,295005647150034184015356137,295012731564508998083387626,247857392611126455057883371,295004613916182279050862828,2416744296976890128236850356461,1372178694709917307612052948517188137328878,1257898213499882300444222693615,152878502029946001881809438293377425648,165504464079310977698883593844226531569,3109856503267827205044978917618,10385831759876785952599403114963187,1252388666269159973833262065943104182034677,1355827192787201631203243229627764478845174,20203696703488673520364641367892215,8276074915343749669611879468179704,10142413177600879592720896649568505,10142413177598518121249085675249914,1388479678098059412730778509784441472164091,85080896432375420562882314982115385596,124236203214690940100156617822187967494631274520829,93546855033419251532023809677952822267536209879294,76739923202985178286896898831251513711099558279283220760699135,705960024374928857476863753129065538767765639956521788892214665472,20690504260254029624098135962820866,295011697790203145453445380,26861305925578472136966,153549960592523462425420040,15578683325577255249032180760846602,1257898212762012445133373874444,4090226434055945436083524837646,6866106871407123196603442947983853860703300787667429269776,309522645611285702908027153,295005499630151183516180755,170161387157184809810617479259624579351,139587233524107021248928040063355519183711330738501,2535609513290770771511893860679,1393962083591657961968578390149843958899018,6277856099697827567895452751600113017952123000006428762446,90989360999762017266603216755581554806519742079311,37488107697127642931537,46773717464514481059191273753346394406285044621713,2074446389646354356883417058697445433942419,1017742977582198282897980161944188125007675701120410005,2268149173217337386396398952854,11419337388781969489485310041801683826930360729,37192960029470453768603,29856974723800339790458168640315804,3773396000990839734438347645341,85080896402679373814427116549086618015,10304702155318891090317716774363552,4708131640292973394198912742988484639278330587655614636450,73927757105603656424429091122974814969769567316044064298836390,1393965407310714202239880600732446370308526,297428516988302005459689903,4166358331907203326721298174934141269420997990005781442328078609251435306221499919339581927278907010192147311316037444095]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1576346070797154722808290570244230464431617335827187539586753872681788653194136302997897635660657723883426259336597801143941738477966840949328357763975128019729655692488238133251558667657674635391773707179820838920429193515138869519311698067789234137983983306235562430661532385840643545697900263660264994764522249093152695614951564601023118309808842440854075379936194924980423236612902691499018713424377556775085769671538333731126256417563154403453263286509394776407665977019894921553210246355312215645713036751749562682216193530354886352532809230830373238233391956359443633698177398818372827668294888873743001910045920758623416614446509234113257321918641583568503327837628444681211286039612519033472221149131116600582115517889099292692056484589180419097068302634517051550815015380333162530861728684733779934054770675742925613735618080312591331178018472638147246381430378708371581551189615825546235728216820570476386595012713468279511421537278090688883242133367639194196942348685825474574393350958145794777070829739123583370676933663360311918012444479020647211453766765161356252502882171481788027248682771517087896859434672840629543684239005653925501303901393532556251160038751765756975023134256946576390802284228270210517031551416703070972169925076902153774346944398297671799781589191275653957374846797072234323496962810779462226098701487735609460297307790402363973328561122137764323997118709280155199486791042910694200737735533068378860708509088042965270421947859069287249381118246745037792231293455596870132865409657520035230146827262772281928484879403501078253712196397137341053165315304217532452267797493088805129036251351553151368067486597597493099061294853022337971157427645882824755005854616761888138219842899845311795385408166317813988925359740771131602362952091876042349716356702801751342734054348558119954593766872659088210626468780043492197997284522009957971945943786758038781757899905823424002163495640637288927205702461721340906608321164447128602163814163188308160354269642578095208696732410571885543874822315331826798197223662082214207623923371509525747198947975278967502045221379783255677019837876278028711113518327314278048589403699013794164954486172638573817584626440516076755392281097737668147387651747346360266877237324303322602076889095744474329197318910256280699210062819653706979406037753390602914228899741029967515896990589676259554425533515038457912875005473992994360362982501288592918730420294528827671962786074754906058181730425766383319967812768872727903069155727141588062766577505773222396662507619540854139201496044002846203712379435487300597823219005814560597164462309198394383358218018532295222753186943076436737009966650210951748534500487609136239250042488040743290566779621741864303200978065879726292232964284079324878128944646537372115797901913335118885130326163316130159686363925877705520100991096639699848195724425593902746623800794798715992294730422790244743051272693800246104602914864832127485596628465764891308106135728378137744408708129030801089404264723859341171730702126230393718762899632)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [303466651949645713753875055,1393962083591539079829074300727540371956355,421300193136886390570575393799361526522508130232753701071946162893,76734430544409790058003468433990717315016251138179983305024208,2198811229143432998579897869010,4468072241212072660,30507200387757775583611032619197144,164842446418030387411778631164593349471,79097341744882419609506919170395841396,1125473186451626883978036085197965059717035851130282902,421299791206206917126112973371440578317005715335933881684692214745,1897365583129293519661027721712026268951716349770867216312235492010673915923702780,1045468401071142651511308239268521523979263]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 225333423849979292895082559121472700012287822907919784485341086331586513454794289838666884963992775783000419780868379051250699861056555060768182825875037977578448667261757299530003985743596857431526750394665858434528283254809659830915315813116674766483796713110176226279505261879065989818940488997440040298246024943625213567180362864558272567639107654858989577745638417293243043262365752361976587634620952662334960493856445140266429817635497044916722173623019186303150490086179561452839332562706985832355731599707519026957383078238827471997453570491265247583835386501901088219487041304117995822490053905176483371513876721704273701168717372967566638771261927023042494081508804231348506406844246115226336591872107847126027405832664798178422881900668487150155477709023671356461659995397144724745950893802231720159955673790203564478918183161116507246420546789872740804907018931447645133146651193828770748746176430136307010888517415307603078857764958350080203297097311186605448777153244984472515240213199213222581897166207024998719264186035360217812529139767147651838379748718662154258082770267417973132670817647570731263378580368892410120382337390851952374522869250008292756963681888874671287403555625171178179498901809581937281248089792463776129339634068277474244115129992814947777354853749531912807437418657648105947508166893800894266090656260272763314983547061822091607926430037408090089318272895878517320228516033941180391460274909841698889177612706829079897168745320548199832246999863343146792453057965748550816955575887101270652135839157177826879924720160739946786629486213746576453240176844088008035245036409051599024780691933724521369245833918802600945662938667996195769228567581299425856537896093025585918397761157017216847554231735646865973756509278592796680961719851379646849951489221269744722387856099232560316977721053988164180760509079547423011901869644860102171705629014291567888909912612158746147275716178735793098986684042214313083614720487065184991200077637821152943166777406821595126287718691933262109274668806901841391557095078802466686773802730772653630914787923810507989842666807630933630493995643663354171383875879194103268237782342079683517431747373278287614956144336766581470011775537184757890771004914853841034422436752357875442098214305219208218383192536788095129037662151900803947943505184661433853096702309251414904441290209006155001763093295282806011631644725035136681776207119030785388367804063828343544622030076020476717983190698005541412521716552441391952644232543778193258393004148415490099327601439314623481267548128621307087244204953422687969412693241594783406372166163676193805438587762142288724255533428393422328513873206640954703114226394552546778598494104920367571486412159706450530312526031708479081388763220795399855620587004016642345704809720465572)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2476177510334555939558418129995,20203696656334220010673421640705100,332930419039297170540693713831586152987677688552219378943365485969004367455401,421299791206060248860004804222013747842082253256308795034804593912,90989450219106275389772149755640831098341042431232,70711527274587149457612052419224980371339342683480471582549254,421299791206060248860004804222013747842114903255539576582400025993,122303742949633672072599960972804924810,3451287890364789724838267161629321832164899899328169822379050487686583,6253321205267251880660041455321959410609881999648418178491,183030494239892370091549165181937446656368306663639647603240347196461445936611090889713096,127330048876504452344034558662664675466435488919113616244678885288435022084535436836775423]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14547436647247994900512652398956554160064881945661896020788513661471107786565819515350892305582170058208738261094123348335942434887807957868644950020966617851368172677915986659239465477039299794829704358002560414108186046199418493118968449666857427099424989928127511130362581545207160817038088373762387886835453065393717870878168364379634073767676431775791290683037579144131825386739576648614523963413888134050357254152122266104202692392153071902213164206538984525962566718704476197818628376949968484190916609368183227278605735317844885305399513208581525301569628796271502755699715402623142660776985541387660810633499153867932466496666395723655946806003346278175489908801481333673413158703808019676473524175240418159089509271954475246382216918371389247279687348881524398591890968311666405478950467646823787150065737474656930505425884217817339276820542307705117753962911795661440405846311588712547438382576153156108892262247586318261128353505304098012194411440104611834648929056022954342292089849626380475555431394045880814784428165402802739812149875625102005896398493458402570998181406051751034133171314631728864196038296701582719172815110339824135892296350564517774716166705262476572806073268894992265090876452516896395189750752534710019191048627147323485750483511618997751674217077223663097625617612987734321321772573356636108435824631002623442972885045211330398234457843067408195062610811304113504442738852258082593770077860932211716839142294194748825702438002237313566061551637280061702047196878304302112748043080832237768002212760977310622392501756403428531504340945828460791351443261311124361561265832364627354566198134752953763859213805183777763670638020308602025117342712037669719602787615950694138433985492385579746819566915841590124472245818421019915795421402446647876451789562163329632113537804264716816876223234351306535838191464800205404477768218936205553317236493231539070449203309057501444402291753943225035686963326936826696845242385166052248909528317676119182226010248101220987517625812375678669754040922105988800344818219592530213823193387731548526611446500753242190116504138193430968295901622782979302912898577933163796922407821834846129450184188579877708459357371407579526511144021433455066068114375860457382491132440887807418965023809354619501266244755040275118641210491160788898153014004116444320398668124908763313858438747714263645221928245815294233081675096032596045122269091067643765737443730296260917053502161569879554141487857294097380519906236523257624334226152786077301555589951316572202932101059230437771676555515828139809779756916698602404081365382298956085758252037607312480466915967781458180883503123308831800590497888122660035246259128477036326635104953614358176491495223360085768051439236745942181547383445342559836742250410128658105240829)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2060145019782139935793348879971,2535609513290770736327521248868,290170533230540537913681511,270827720116710870238635626,290170533230544937033934443,19797979183146072394007623774643820,19797979183146072393871284064364141,34158034116415076259921537850680942,30912848579830808992089977644918383,5709671415985387303434368606771769558005458551,696981374102704114470388257062384223168138,155536227854777360888154419647360280204,696982703330828668123036808334367241250477,304684728327155587584370451,19797969284462789104573518248060748,295011108070930515604154189,93547345693347827313425214383599922374763055327054,679631951825651350890094951176906342563858513391726030494179141464,2476171464524974373866021758809,249914985616125770868377612486201550683,1393966071762314178257234696002224296830812,3723878398533872721526152505182,2416735828444972180933292762976,10385851615281973592885236000532321,170161387157170297830697546474456098666,421299791328815557401916632947319963531800818217919346439116203884,11240904201946482873911109962944863990878250870,304684285605361614123313019,3525793483662492838916586088324,336095397918854265183119238,20447016290455841378974566117943176,295005647204103772118820745,295005056854223827994552203,368631591080424694888637039356013812607348513493004977283280054195,4044307961255114455027606929605663479953927654720903976010629800667103,93547479481511388319857368944762343976343047251937,51428197168724968811608881665701832078420831784743853808855023,2367221859996695764190116358129,11240904194632077657321082475800988474730751986,1045463084321458406386836258581723158915059,718427444933294495371173667334943295648321167453759477,92085487222346917742787943030063242167071763605497,109624755009618986355878185130193069588076818606075,127330048846858059879970398785649982788155354468953989245283439668812807062478335142438911]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 77702213802295201113236443434916592580959566102453867363139873913857648087841104871040314312905099020706908559991779722933646711555117222824225900475964134409494067384415262234234657969692705180521278899293323739746189864140773743896258833317542366036187955600015375342165754721511826749063357389558882391506378327855200992959564817983814163090432202160250506377719731665396322618958862656123350380827833140059574406303928308031357404184499750910054819753629423029607402379064558597472719737459005862403448161001778296094438574253738133104156932291645130930797498447552601120942512006040726181753747743859349568890227742619960506570302674434731111870281088820284563218601475149578331828062427322080659572057213256935581400454385368093233573521939869227232410197466076843497514058597723424747296330889263729893461176830612174391350779273121685533835891781148780209928905488926979198103804628606828468451265783762526448149276580213512017406297829627727790007323133279550685341675914738128548281810399495203771552372579705578543416321690425822389361658659295871370861195913486036714999453916194077812831612287953532868103035366814658044808494091882480002631272392026591384070061263051757283472269722265707544506753860637794023450075375309347012579578584251609974497667732739802370588755415146899766843154151108981087581193441707220762566297155046508254787409434176041308420721012755752386963560888103370901005892947040088387964036289930006451658588867318042750758623821921353118057906355440636028747866730320401657154211062314859423157708159072134847365576557294651774489154528948723819560105585129101781399165017093443772170198910861826764983176188614617734744266849654677975427697856770411525128505422743363854285461325492864924632813419353117961299178244534301105754652127180904649609362626197703398160838460045718495001054984145896307080920427974224508254299805554643859414458839600507384755503121262819361179897823799325506247519126077020373951003256704046911993033978151187037217156829251101257695590184939918479230365309892168854234915158555128251868997145023565288587670523413669425180337925678840849371281982286364712780392319692098206758953059720346579633431878545791718360449751172296588762028480666022587147601924630116704888576325984257507898678918982448093082784213608720094523401511398471075758017914286889637115217496659778560740715254961958895636635950358966088878058845846484198450674811751836593310412472477878883470037613709919276191376298540996823980305818299819146858586978603156993830815407440275037848969969971737500276166215437540703617387661088760947342787419002416111872498126250633725184658725334437948886838920191204077085097592245479347895065145233370054422724591258009104108617107320913095943733863049658419661310598524905691102622503819732211528478812487468350362345027696257968491543987683283901616033033083638729228010136097988372642442706998380033530076950577588168698121533604740568205895654646640884143484189107673802785418937319695594764040145360)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419337388782861697620751066224782782472923143,1101548406923457380891829640977314503966432852513925187,6228804268306134036570182151927231104790276646309555251276,1393962083591657922072845481041381256341617,38483145924899734841401834687012791460856336116994382857851280509829787621531528926002051227605730839359281309838,16772011690213524925641199232271284586276333731,1393964077920498819859670083280964516063493,2069085621009077348776968584234575009327369,28272950397857911568436685249058938158901062803873609393224046713108343081,6277856099697872169385849812707743173635355438071004703178,1546370693509470987077466575958852003047883,1546370695132143046400389236936033060923852,298640689669089370341255629,84416120086088964778787533428788537806,85080734143396498348309954738367801807,147561671156641343425593460808686709202,696982703574227486887171208517129172658643,33797804220431612357076,10214906555372179884173631266926971568894519766,379621155166037741365799386,165508683444502856727807335636802742747,264781025523790604961163741,252573928226992393530623672071119350240,380830082102672624698436065,165508683008697186391436011189112416739,307102579389785554091518436,421299791328815539861622265408762546402745195094809169932078459369,760349158389154083798788191783417378767474258846067179,10036511498106447496366191210879540590138108398,15543218857899798264208805380122552576794081109709967516856153947990950690386730723836,1263270388984785598512645420380541576817150,2535602258997046378520512834047]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1327032776045488428171589423526731826392637973850278327978594697167803782680828461748415107399539735024236590439989247644134733226331718161811752346364588756124194410068946414970556916869819772146975479223513753252337091942843984791634843014775991414139582621546812780242965453809685848576624198461206171235961672026192045399738956944708040451376591699649594788509016073527987254133877941096363621799408517794769805672961052257817785686083905574668047317923321795114779561094651254062085767465695048216391160339820292033141540439671402182471710077970923858932358986455029755825948052309045591584471144532633139096972488492285956113764682660826386912422634424690807456133731628663707094508172666237581693610316303429132758998014771440686640668209141612957326303431963990661045182479365512530661340686842356941325850494340162081186848832194290436703958978200474316695789307871621474955275763457896473517942343761191457363649252625363727356309082295124865410924393762807699997055524013149104632562177319830679358783330318127095678438975866459191102281799740931554869432366493603936953358814735789525407095037143361228876019881462108503202863864688752656610524536105961644623862349938986505331205819682731535381294139011731486996127434869682408833578648203198091983282185957367956267912387848741935955416067512107681046456580029092735034307462645659768539751373419136341933447127711476186795756743735176467101664113018709818606807401627669964213632242060112194407422225553710061147010833419766713142668495433042214173586908092916349928220028583195494662897109217240596832461283926619482654895447883744041737490429552091487343092335235092712326218238751418361611288611466178021968196377182922896076436470154240549884341101469286956744509609354961142489699365889737224164395834979282496396263617574983032879277039799242045910317294203569494923985218429117680160023372704325998351240478771214389687258479227513944766373558846963426519249034689308987026198717963105902847063365194016485421212946900019931491647882155353386827239994854870350610500096049130128994975946419141986709328932148401229851904489958346230100503852052627434761814299493880399301425190992556126532357649314086761991875758100933858774348792696877041137874004488724436944347570535654012330358513584283478804422708462174874047709160427151982506480137017566358243778284398879012195475339487784544749727749507530317921323669061053825068572764147367249490602231916222629874856641378716400862010964167638782573699276273031132639570372195303187797695317480181726283270479811854602281956396953959277484519410884903029916633462875865908523297828245480412084372035276209790678947629286468719514659545225464603235488316216819793520137484282865825971446277488328504494071875698677191873051094365390251252341397293196970856036695663706585406358325462139262353819939457957561321994897767926709193276689159233467313184927840497274325913892397548464)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [25477222188486942923629927127132780,273244834823031467629718125,1267801730861713412171815627379,1372180684819442497272825006425504413002436,3437794748976920248248177668603167574469123997323755683600779583597388,1822459324789465032247671532389,137396319766231857243824705307110675236265627626349,5983569059884803091683890205939658771923273944041546329000,1393966071032097905252058160389597572377570,6277856099695865047872136950395199037847122715079196191742,85080734054267234994841383487504133119]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9036119581063172730532480520969392015188915782064330478502919167274059426453154032963300081686261682158856981257706816020284322559900456944987375783747334822819683331014217307727878807632625039864162047152302582985826998176859039103550810978173868865855869391407040116344912069733884319493848306502379132485031626808420965085169888636848836603207188524077309581933861001640891467325173571593591563138811191401980444270956824916026526042925147291630184308467512138859934818985981086666312928061080106305487178233742612654171925117135520807414870972702288660585237444677713230044309273772747067828343561434344120206254127439949893098375838420794730486176124638554725710240955950954293038591250114160899203578936726122083531119627595238312967088366490962704034807352226633861826588339378424939937434310198813809250789566018821172301889519640881208137450756816863645561392083923015481178228613732949993629162015919378681365385245957562188446492188872904129274988047221492087954368812776309991033746756680790199310883090044834493907819150352306530730897002845862874187179892578324091911893467112262317463511726853041248783201050487319687156271803555193104843658809004290653093636515435031372125010791156742583091403523039087846160899518365968973210492324221614470235324918502308671185849191059464085896405038150512438101201019429414075229500591136891344207980547831533863126192215697701442890549574929938889831204990282739365102655998659211423981052869712860095018441157950151588001569369323364789898580615729019993797565717335641407861702569661649668084310700737119565317790561409385570752558996105987100128685661416171327057013820642922603157132179351915984271025029145843012053590043379848761769933106905178300870871334466537292041290622014789554253399889090652756299163527039402918947840036102285815857427344106606527512084115403475356917323588562133596228557436930555626487140065157420890034840495037417811738518450102058924422635980803064670967151598743459205906821957545862085129850646082393920634649186819224321114287699354611178550703291871752705712254236512766949828644599825793769794003230274779461479370096593923145860113555205198360207356445262207684281925988666335748501798507031702107651191572111961645886614791732678051570573970863799239744559106736506657132033296276956505374869625903353237762917877407946280300123570383868525704850305734836365254882755029564812462158801019593548232662890635253439733615187409716514871048493884222616898637324071540212708358563199625035861355029785248512180311765455914634957834625614790085750302090809415200846563099391296878203394420180191023355741693187808324452917133824765771587452133114941883432983281392021177873411578304831058176085396203079180981244808045924897670341868249682515837943646705464702826795784275104724088363015226582007417731924750625557110)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2109692848188682590625582427137,24340010752750362258767647353646083,1312271049821400737251371363850716199267333,3525891407391751382429267536902,232135009168210984311368714,680641837828544597238070329682994186857634,19797731541939723078021076520545482,2416716485631858346870792432951,680636519618447659082907559281480765582811,1938410545323262848902126572510722506501597,2416716485041508486719488568798,2535592586410618522291388591583,1257898212318335824243342093797,2416730996874286876269943762408,766339855919905401351579217577534811880131379311062506,19797929666752245684287226529295853,70156806839923882990356278285335117566760517250542,2416739461273719729719708134895,167502525002367305317672434099403533810,85373291807730593356068049417017867971049097861900091798007283,3783299521305122776650426035701,51428197168708526472168556532516181555372221147837543541026300,3451287889560045558661159177753550450638176174449988782180454110244351]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2412412013302538212882912493285638603406754716325605960044451403187967441482386729165462873581316191446298719403190473238470529734379278443712361029721116143317748374487809026379224756976642651538069338494275299184683890961365969658104950149755965662158833741174876701750659754209646643332636966600943226425754096761927322339488253657705307537033499946813262398110680295389049214189905890436391659228800517752420868663003957851115183369371992053162024339582367186084726811570617537506323549662219378110451277964079171302887706127310813082361825646809985713819835968039793977705134507131334222814672909705100917548480749296240017694614202711649840036425682227852707507196323197281295174221878354615127175572043395534036740606956465560317251725237912476613831516655466871079648187041801534771248251120647354455741453486150127970041496366091370665674437279564711694589336944670930929876611714310087042540464931216388665820411217456359979182911576026114895704147568423170099404742682934985967507295397799374505441553250771424708634931053122000352748983413362764879305725162731606087057966588588086987414872074801080361938223497589636911431108764951484826550155770837225964863852519454297713470645928792468068884767366593860842280554066433857071845117898226349196508901234065880099077164996951457078115677710451053602222472418563036527001899224223194309485744684216666350109433623119405396466906102920561559712021555091806477281680753508812417856736496636742661173077305883010052947767419696826235129527158848246069411622905441908029030329650619373151656975421268268532131943009853445934504984062180114368438403154739619792810660244806958465614392997694155847995086497609206307999586250036286648020251953010044043379037732968402799905671838306459045570894409418348460046874811386603738585109848623568434700964939664354865808700138795747756093543710150113713217416515076787188605094044476771552099305968095424988917746098627386756367097225724909219482581899586753267960705841373097099072532464694910893289031510248753623069452731724639219310312328355149554906116034658086027707146651288443665675630937877972795120880740086112232899965097119077215608015223829958721874411040612395285100882235845708327135801483084691788792308563844437024911660148771136822659676802533081745597582251137017168505010717131268147366852865277775829866522381812859027994938610064655201338374669166951789226950698360798846065266356606863808016951287260031451925781198408563592348425676534246604081406059075565219949476616021310419390166045070940715550345677349969040117001562920490397891191574249961456833484104142965849782073947654885150687695607540453265607824380376640407958336791346071386462738923175055931725303138503325245279821850048473040039820125731902399854174863473471481008237981789504641277311188390739659323034014427923755372203312797736504700171502861109263420694339346)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93547345693347827313425197458194068572129545072129,473909547334149812540026370,664272391165903886100738620193052010524165,2387028896198043255503705386503,19797741476890780271250157168897544,299849024472097779043282442,308310177638429583765122572,167503093424890599681239890301616795149,309522645377118313494064655,37783526007417282211345,9902576341870610244315900287194822543465786901,85080409535713575534448358878604602933,51428197168726064937836879843701810974242213242972673273671349,83086161844304760405037882040575766198,307100218206544119268912823,170161873905285388824714130906931015355,291384920277302867188100798,82219057465772380330477606240522297601128587603647,421299791206156033485107660652781537156393772726797446400260878195,3451287889560045573627301854730890232038616802181296449649594126479344,421299791206060250321551086602780168869290082378817019165212061684,3451287889560045558661159400815449608737536554773980568331332998836219,766340951912508624015042933065402005951946698797363199]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 666203219664789387165672685937533096847585503385485621306731881660430892634306931697229573618817358150183885377008855791438768638133439644580976547749051642227006691082992208591075896735716790241413349581303158593171290314682657216150267128853897719851990847626399351724682795100311183756381000117421152039268464479533413888394945349635153660612289871797021732638106780093515552003198375515267306066289690015445916477821484674198323347036866439075925925012291535180232150634251418081114990775413185707693150439888383724487627153713170020862668253795744948494344583603923957763504438313627307887200229651004727630298430720827977599232856663133683611185781453832516165038216210234825365655125472733871032779443182583356562487532342361408245695672896806214503293182089439396306970390601431625775839179083717052082278925360655398506624973784985598842934742547855256771923340831075016059306625321650965252102759194229782100812557081243792104153755917696195447355993058500081588441573906647575006744224331770552255379395728279358454946988825552132422879093771002310447368236369873770550653115829405486362308505902645080728894535399260134301540074018329818753838185160955570747370187717203508187273144699361673327760060048592775265115843868243115975316089647161985871482068523408008962779556031147992153884666231757221634827486358276289719806959304891466518561885382992045819990153582474195820199592588483533004014467030822757355308127281719204916820050518079310824824965248350556292702153304295864244909688045833614103917124152799071552291423802728204668011097027813391773686671224390367425932250574103189420263462822584080923468333871806051311767318512912620715898962133823348570571180030225813182855030954881614834259288280897211778326002735713074339684547907618534399921332043232337643788309705358055881748091512402266058838589238798441986692958030697627149685421611841900965631515803942684383725729396900301026365901604106166002357884441659527421294668361729154625511461142996044716931811612040946775432970946856807167318823489000110956332186760336432110478214739042177385695065460164488741193732357182350866177959815011326349922522626126910948214778298011259907954938552334646476555591942428354506147392715916296017255215099906288317803222987037842361906230758962193292058081717019017432027970544854705748541717139860595350908953714233198910154192921451497488924126304611765804545786176776099787789744682124094406724983727619092698533238480120660363150093371066973864651608774864870634454180499381817089257545690690604317990099321980486406987188373218600148571668288457945031577995148125985690051055499324071618992790232788364814084357227239336427220144193071228537183381655424508996928754837583796092737785962813163078950877126227929408150826966491778251117543754281252230859219324528697069407797367299858596517458517806136361927160936350852527135548163882710956854204948195435389378846407788872)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277856099695865047872137761721297375766318289577011228778,1125519959678420549609091931169308163338186506872041579,2476164204180808097877741121644,2416691097156358493951907246193,76738991254134389039796247067680256345210323833075318873895035,1393966071031850317244644310608739181801600,766340952314009159180095188404098140416112268928888965,3119755188173925650712102645894,13828062789775710001088009932119039520344322185,302259497341767516307959946,304682957223349409549299852,166173297392874088971662289904080105614,766339855919905401351579217577538943950777501971558543,167502525319324692124102191981284438163,1230602618687999219108479152696937492263060,1328622551013761495000039131164962568810647,304677644092602646525292696,11240904201946239534567874542024647284098216093,19797969280834093634738913020620958,175075022477889252526510515681333004154792048383418211782649415150373573144244956622008482,1361291649078012085359843089529713775882404,34535710009978527068329,696981374021505136901748869718257731154091,19797890041791246993900453969014956,1219710258334838891068355997659837873008815,2971186667128732985183248462002,598938176717083698697919056325898242928820,162184315271867868249004999025422348474,286549955481134224069636284,15254224195458713541794656292778174,344562011843856044726563010,1238086328017407707915699925188,23204007592447390921342438517289158,309518217960358054099693768,25232248552812557963737163645890761,2228560484715800073144789151946,90989360950785950555513375953896791134334231785677,280496766210982177315926228,2416716484598732565962380062933,1267801728500530170732697530583,696981373615926283982157780998709385900249,1238086333625290016693999677659,85080409565408413800796561580231373022,2228535090779595582482363756768,696981374102832860234769138482382531113185,473917517336552123994419426,766339855919905401351579316616369308565224399240605924,766339855919905401351579316616369308565224399240605926,10385851610442138153620638331089127,93547345693347827313425197458194068543542242750696,2525629821499131894841713504489,459410260233473144847773930,286549217377184074394120427,304684285785520988619190508,276872350151616285113725165,232141652212138812049338606,232140471296223737095270639,232140471224095774313165040,19148496369050663838468216095912177,19148496369051549390322921769414898,19148496369051549390270145211281651,304677644146914148392284404,30107896884559181426933,15578752650219602876309153001124086,37192960029470448070903,304684728561435147316408568,34535439787401395220729,232139881000369397924507898,232140471224161745010831611,232138700336730668893876476,276872349935443502999941373,291386101679608872731816190,291379459914943037265293567,232139881108508565539533056,291379459914956231404826881,291386101247263308504248578,291386101787695263788708099,286550103253245176680165636,232141356848038860350173445,232141356775963674126201094,247858129832294062021292295,20203696656335105760668918731911433,19148496367843361548555433010409738,167502525477800362327216208232658153739,475136182460442759760326929,494478995574276826555625746,479971885738901276459151635,37192960029468032151828,166172810664572085596799311810810753303,37192905966481294405912,11330139817942382129306217776968309190312735002,1372183347169914212205416664885400001491228,19067366730638566166198817048113438,2387032524451385753643362169119,304684728561435151879811361,19797899911457358106510806322917666,1372180684819442497272825114500898470932771,16633477576990554415985973850943780,19797533476369583633666135802917157,4050771934844069234673156010279,165508683008698395317381757370287665448,9367666406614401646349719095611757044811957797764065046825,18580588888059896830336919777194282,19797533475160657814053705651466539,34977837320018503053613,82962884744342205919201043844837200020002259935513431456756015,20447154959093090745365942255399216,19797741476888418943878138688876849,167502525002367304874716382547309670706,86604008479782674370668352692182930051038663061811,1393958760278190457589279126334011709206836,304684285785520993182593333,36602159508052907962679,3763492480381300654498920673592,3119760032732722245079463244090,680645826161727554313344897034982282670395,127614975154847317939380184832885928254,15577900838654786720336648629006655,127614163531601055678312773031934701888,1236243318414406206763265006525355989836213385880023362,493270070439323704448004419,473927257325489637652705604,479971886423562783526236485,470300479866645750128587078,484807589702021300225061192,493270070511390095652696393,478762960676014545556222282,484807589774087691429753163,475136183217170658032103757,127616029998616332367294552665055310158,3892315615719255397562290450767,1045415230003843352996321075293932646805840,15577940457572337426774320805458257,127614488228418078286394785477276643666,15577940472081513693895267054530899,15577900837447484358381668963332437,127616029879760787607634872989960810838,127614488228443470303939665923268063575,127616192158830149749253019072460206425,70157654388041425697276561763165243890509867659611,4040868419843187223391062995292,127614975214273275823504801724095738205,60264884848223842010313375735204991476347883262073214295224671,1272161182876387139500201484814552190291458146564485473,9342667549354536019291272486007612200623694487225797226871,34156746505225290970786595963875706,304677641894839427003232635,1383075042016412920180415109650096919064960,2495977296375096620244014641537,2080011867345974132076659447647800379879811,754365042254696018383667387512190742294460996917834118,696982702843813119293798148591810379395463,3109777922941762106782305399176,4090275999424091673941211459977,127614163769315770942289491918337094026,208713946784002256839533280177427558796,127614163670260012813214046738741014926,34805288373654612761776108930773391,3109834742898240070094595469713,127614975194466234899862878536487809427,696982703574217583366856853408537700708757,83085512609118574784933910580807905686,170161630585654890143341393010522861975,680645826161727554313344698854611398046109,15543218853376337833966980013097806934174853482940010037371692509696816567210013012403,28272950391285735957275586377995162828002190608395223390383257827429757368,127330048891325840318510335703235292925759485109805075457456629671735615119159049386373565,231612340997082127934887834225157093031194469839339140345502900911009514303984,8544987157371841129234285122147283115028402401372680458490940043482964530441101502151880323543549,93546855022534868656704007037198245770479328571903]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3642032980642363343629010996837395096213682170800036221569769974534203994984302652378766875699082153657213027408757004637107531817245416903467298539738992468087622424125307657965314442060692488644323316236545042848836746014350235859382628153055004115152983443169174952493643022514660143006505691449979331731040041340408805114916283213501786491949226549503484455825180259041556284791509096219157865341416212497773119323097255546889909383498328356446918513886993274752562335405720135714202928873467165856786987453549627225970303491764239566917411641536123147449961954267763451405517530312463328396508792011648363034059406138091809890196576245092754844321438129340297430210835803581504290900228829779111113552587611369323042690439947459762716946757400847378388615222511659444783309347496918929986830964976020416959401006386268919934496070041409312036786393869231493559729020280047639435272674829694714266211268666398802265514576097337170791742138478785482887007568946775551237057835526978378098330168305402996095923536282969269201591740164868965406459351709462940296485703772912679831058685843827675397983606502344066624576916536892834833506188639379984023856830862968489935952330994522040720191325143597923266099814137553797497792338354441544110768362487374561182252274424722222804069578503757119680196219248114815985204222421848563392391595444790474250921990125352653016217537805758024940155045470366498140084192866225216887390009692434882556595312533542366881630858760105126069919248432976371411591948926253920224449240717501433716016584095473986796536852251140181185544849837621131715053552093118096615356571278969152114241465306770624227841229573760639514224357232021865952068805473235520370174619556703074811701406879128053840348046347778233309384765652346766300846794703082673348239391288910052024034272745810462910534466893757555249278802815284401155081508505240567715006858538527528243409443434099400658970599339523205293101260930138055239203305840561718544457004645443790542653339107055146031620694497774326501111323051737783904804956641293990058502212114231101139038352278032033095153541867659314259925508387649230320110829015208598090789997518518803143229586277333341285121401812230831127754003652604578181069213429993252413036629409633635108833467135196880497237001129963765454171535459505226279971640987845138348578198436349161456394945317113495760310073895272815620408120393086801754704846232713101569705388672732989835878962151835578639593942915893906300878690960702472999192164753546196889511424728387413433785597693677582166878437879602080980230181023461775175350971140347413842110667206746867008889598416759859493142138290740398938052166032125949356453207000968039263296753770339782215845408476391459179022128448529136478964502475033157362366870612995331841557552186178704253035907302902386490609455254945104271260317022551314186538417713916383264853964762080107451613273380890183090537034625603622790272399034810452813827826564850456337796713583095143101979721455466630321186719189228073216213702081036144612677671701076269912602828212816232996641893612192388002648467123831864256796911247567065392307157193063684511054522645396323762605789932761184220982305030448698092969479418386663186979698146098020825096013699171796415549530740074187008804215401060208130288342755638773497505978577880563803929725340136714831094810583961875129780721596215456305925491353287856568923994232898705639011668443407216059306892187005709275902281310076683417074111407287472483844342504786290572444064769259006639055579487457604213274356329298624767389208284965)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277856101159686017149532159635409506998850238848967815894,20771653705709264943968912407671512,4169501750285561473739338232538,20771653705711035759335793118687963,232140616978440181561406172,76740609760987851803560341701909681418725053524543965073191652,270827720638989863851307750,30992789678531565426005931521192679,6277856101525061693270279776528549484924614680775729525517,3783299521305050683868794794766,24339891873029890508270741239018256,2535602259293131206176607089425,304677643065920479614219026,20771653705709264871904721296700185,20284796636178778140847508823618331,379611415068972046080717596,1862087913304042560185091044125,20284826341901213554203838450348830,3451291182177520586773809186906604455358168411200364128472871379841823,1687995946017542724742188712394883097899808,11240904201946239534567874542024647281946833697,10127305266643335683496221172465478517476278211088035754786,21371462704820465396302553183756470233739263718678980930499196185348336565458784006947,11329998260472631148445881274816175637263266601,304677642777650522117649194,301056917940763960295830316,291380788206617160766239533,153552027870888401300796206,3070244840157428127490381034290,2694010198065413158121932993331,2525666087502454565110855283509,13381971624003563297959823989270695592199369530,73112570400034631041100810131044086587,680645824214160630532299243144686900753213,2080014540567569833150925644613477519569726,5709671416650001093292444353842937426285736767,14929656102436279525083733486220098,2535592586705640326683054879555,7601752612737607811669547053758627838434506500152254083910,2535602259293131199579537322823,499301269460948690666632008,3783299521305122719464814523210,38569529330748276679443312723750706094133887686552643399758673,2535592586410186176729040859986,309522645683327904588477267,1045417888459884459773189443845650398229332,26046009726738625973202508397050562602847555175148191653511369796282575001733816955733,30505942512520507678364206554198871,309521760131561158234911576,44215688136759866504015519852659247856565772497754,1901694740858665034627885839195,19797741455132477205904000393687902,33059303885329165890404,1328619227943672996296959893883611592536936,33945864616762796946283,298640689542953398819926900,249914985616125778837641376060657120128,2446464529326170044689982731145,2525689066096335495486969787315,164179455290242274341624777404026205113,270827720044578493034312634,3451287890364863362453941639974645408694267692257474344215942290912199,231612009659342525769773994996187838619359097216079153178781849089226895700950,231612340997082127934887894095206781585820400608143320566731608272657951142877,231612009659342525770068267068031576745857138810335030522253335841215955645414,21156333208913924087378193524675070982826194549086459797605003395350965628932499254942766260398055547410249341202995658667007]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 426436484829595723501623493452086934357423782778669863103998372887572125739433617738777501691733684017208275482185737783031822296074212848871414425742429058559880007251317962390743173871697286000258543507506509843448573189137251934572500954302575768340427924035716477023397170548084966237335948516587561150266350137103816025890700309723371483084506693359349506191591152114698584375720795952831738034434430686773258461443671928024345717835790787033839365281552867433941004233202850365161299270788337439328049794893779761110883956863246585478752273293562062823259870388879246690940499437202413563416521918821390617205010446715499552055244119523382839324517606334400842491601648891680117843384243131312383367087701711385417231846862904766317085688960597771978235876067211809058980481437169584157566707097496573518553966550693392794348013701287018634128630070152794743723547246924404140526256466730566277750689421320589881016268173084415701811535770451992956516292821726646029577602070119854306439073662570091591993095834782778514568680332634869913145956201176857493660779425366396324640553992213490174139923219221501174019127393214896751032122895139256320306878043702454650996161316938414383449616976096729036269696087687653658666187477335229923870385570585880697497710354058749861540583596900662094702955595496995063638138524292911754271778503761991374632811577776853262554026869982552791262345604054005717879963781364727792031149925692920419017600242823656554824254965842319668180229806702899139216435150008816567902488923006405371385073072385908863443415316514306025675194063626504845115723986308809423367973915090812996539972524504007788566908583243642993020046956472247257024217374938400587197204030857400029942255819412294360808243853696940520202725609807390950958219216211248803323038292285727492296528931819043538335083719696849183880278414260494909509702875540979996969869572924257128353067835472683116337623706087845233211824729211602746298986435472544223378084650478168384403439078788615234806297543964028489081057044102807031109786805588270034724799828874075253024518681913729464149530613606480036201610311417401041119058596051572878387835416026547547667296544712581190866035026869361908995960272075515222967618616089345844112444945665335875559301279534308423850651822990167312535295365838336624578721482791437445928327728691138401073581137963627041866448677365664960696295689972093351478849580154230050190079345062161029116421824552387493336440520645172403833831774845423316873950226812955515972991810200689155746592821787258297292332592293857909715994034216864828902248775830867956382284809013556188956902721787983882822539721803924076888477715668704239030246968841162450491954868924604143784589878789634629707479230072292757667479946304229130445968417286974515680935921648184552424514015479101195245551632366017008604139610365955093805177108249147396413242756366073798786544798005330822845163946198443049375127219461002040599204150070311172688760659942162123405714990617660139083095759286989455362172612068775883068488769574035594318913785913167258117372314668613)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [309520579377813059704042548,309520579377813059704206390,10884054157173983929105442677552309715316257849,309520579377813059700044858,2515792794171035066521210893373,51428197177706992900703139687832915723376609419827475718780008,276872350151616307126088810,2297839181978405099142073562220,36750364191117461697646,256944842126099917179902587267635621210553292549157116780723922590736549327987,164179455012915898329297010299433399413,232140471296223759107634294,81091264709727376477944521111415108729,282920816586847323932341371,2535592586705766442863904207996,162183098000440417124458994789687243901,3451292827681930779440519723714592172882928613059751451110706340869251,256944842126099917179902587267635621210536012260673530413475481495362978624645,2535602258997929242413932229766,93547345693347827313425197458194068534743196775575,93547345693347827313425197458195671868990051759256,5123008615041826321730677933183291747375577938262663531604259395351706,11419364614695528840216717201047219376259871900,93547345693347827313425197458194068580925638096117,1556451664237282301934166551207318364106123951845641162593286704242297209581570448678833665271,3451291182177496075843623277833462912353148433287679179399097096254896,33131671894061937577071221581881160543247230317607911211023854883316479413,301054556253070959705077174,272037974930653506043426231,38483145922659990099175135146607006016983497658488990872538377126668113005974213999065050396204420282899248231935]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6594137200593784776434193095898137694739025698001520437115333471647795562742408686648404705537055766902588736471903247227150051447605015601942783047383290555334681799103215913433240767565671552159574710643409357317130684836436934376221862422843973985347699830355523891933209809860405340128334557485633586470338980364571800744674558900947078709004901462262215522475535909945739024723705791268511491183380962085266957470992132433975562620355458705072138642347454392268287778575439858063533347941182894555598308567565771686310037155068199168587878467485340452660144886900293960786647554727057560038837428247575907900929361803970483151402581512423888025961846221124648212393171152634991603159519542728709907988639107592399502021647647930167267459229758164951187050157083263455898443900433980240920284720702840201458505551907926359961654408606771020975516841813384303202449329315892710164450031356415035918625143970335286635904463120433668345892709681187593170215073120575828756361143919498447123562593858098491522902873689145377066227405021462613145768743670584859736339183555748110108668347738351288493312489479486057452641108922992921120440788875646036374488129871698264575036778167561827786528124791500400037733330843174845478121435965521127367913451027145372624117180689630218800713874906110974883992603087438322703847987604512490687995082733151415676827431486229641040321163127681296712202614099621487723923532592859727385381777758086285767266277809396457504288663542272992675618032546699683641359983977631042486870458063507354167839146439595932515766621350546423184041141334842164798560763520229278190377527464955334968586383650278180869022757945507890322051860498729199473233129854481329532212596554238269486243892356304457437577407108358908967154174994366361551890422018311865997400140077531556299195620288241028890731799161406561912957887910103556993221218428677298046280124197087101422115012741655393132292729809538378714105256137161170961441702628474611019903374556197735108596164387387977862773143098421964498635063057352900319087129039557985597861425581502423508516809404502258519280374140199017980710680606662415486829971025889851043156067728204654847140064839041582520217374591247007120914105447936667021864233471778299522371539156726611018010667305836161508680084081973548212851824797493723906224179338013935844249644414188453778992700343401942647789646125694312409044774665172209762975199391688749123069291880531312832872741000008700209191692113324232450000807679155931508358395346267074969378269328833202769236828444054676367388936810440382265001205194759177097824971450057558792956739371469929961958371713206454252559241971548880973379031509287957735096298571660124801859220425718946302613827526574393469132992899778326921508045213832977446162560945053515570836434785760137367451398862487366884043812750989719352644569546697503007117983253927402697821555536)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8564477174141454544058284523454543496356476537,15543218853370926730019839722874042410592228248639418773907453713635035250795677005454,6277862088932028249451554723418264033095074265886224201442,34536232493511633549027,2466254643222392087803586426596,2416730997464690779610332051173,232140471224124361615488743,19797533476369140695613616439703275,1045415228786770024964078385263516754458348,27452034149688306284271,291386101481450489127515889,1393956765138023519500501265801823294076660,2278081712621916259063003363061,1045427857994480340233488604118344894920438,309522645683385090199992056,1344958098549119567596820428321615412999929,2317700629729882789383269005050,2268163682245922360590442968827,2466254644403037800105506780924,1328614574347375814909092237896666904016638,34805427035030336991898036299478783,301056475002731210129553153,19797899911457358160626569618798338,2387030109404047977767654930179,272037975092747905303885574,308312538623541226846041863,1938474340558704874062212580968800921466633,25557074188146460631675569630525194,227993065104934349131499269221541230043184663186733986236762416691944201565974,1938474340558704874062212580944608443414296,2816385694547809645503260809494965861001834542748819378861636239664526190474868508,170161873905285388824714166095598073634,231612009605332118234356586849504259937337064997487161613326795662424418465662,15577940457572337426820509152196480,25804132163459981244594404377323219110692686125396226031686882550268004540390947567508,1938474340558784110688535874320283033810858,45611539289608917315318098253346012972378520339803617396729421340006823855,25804132163459981244594404377372282913973971417039232644594388227986706042421149579194,1043087760153105468002105351597781689969606115029209332491852610240350253582419239277454866423,254545883396948936553421335272080145210094963904914150574492483091743555797958730509749336140648639937781281652321893690047608831]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 713518471923963811087410815979002504419782366503926493652748246373203232763913239878842428663077554167968737446419528206012038743100671452342182675861661492816266419847324715931107703078373505913184266309843017484803034401445426126404560301164656909057302921717145643245476835812038213748183534173875427185350538335832870072626903466794112349883800743821155269906049855879885256656783519175961576112351685774633362731730223523671575392989677157991222119776175686855616192616759539046019180751225620854858603234270089744818561346856422585508182488262021502831341398043695282155005405825937057494812125138122297916416260139935652771238087860050406090410669511169872844660033849081868101186405354031419473231562966742657179403077889330780077256402426104026152197684838757968717799252437396865888115416526427031370987812845172539394206247587538088477722136817373753119786260074855824731953576239913462123857412737590197577102318783578576226211163737753481746230789016183128457003784524530625702130276844110737047924571973559012834731702419127873476784025526323456587081538482202543048752986171483303123508139126239952183625641800978541910669181634731416694064705192113649620869235155144426050721173600530813371010038739530848784365482734541467427982291083540544963338838793962249045063038469869213673316204023559715161220026083705276297761986090599843567654350869481523837239469775227005834274903431479760907097183450019930392029721001968631104907937574276582829437404957503324307128119025747956313913208790634649919095237080479640897521549655747977040211242152913155809442139972633813767553714543573493253944471078398136858619396307733999802647189464439563720972383899019432447498105411321682395258620163982772382347840922283786414102863424321185576740505321697068541901867807456287915453301878869807767199841887337770584536579943428812936875449925539419917068879023097794687157674636784057150786587401551988896259996373442634653647989390925079095566826421944986784470196696219104115989330487813604667339903401248169574320684794847811180365300227806094713005562102287656327682933801854573831137857880172045504351166450547638811515463845054803605272120504527125705804206263983980496698020726264135543142062969226717918879276732306865351587445177084350072011590276018932831852264930376081048203177019677521302780838573804972059907563660387133759192371489408156429651839464138394837735674731761265236037628794449039038569696657162555418626841709272746022697425451286084254507865863904402532481967462556837396743598687909718043662893231166904298865522549920690484565350778076150469424769637735025706694789810637962925362567664007405653499689851053820875147954691270874469592566966086484722448496353955794552744028107038628897483793119276931359009487922285828964064784829029749566285785100844259593170949348622859732830239034789981712814235221422176175578454352095041249528313763054459458875693425231608)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277856099695865085984428444390205836893543096167399602626,37635807906655520176579,1328614574915491267409345690714395243461062,89162350121431196292600107611692528535012961696206,162185370066125327062785836501350496722,28337477783860356856275,1897365583129293445611313945116646349386254530888582946233291273532222769099225558,3451287890364789647012574178218794894702066527750331603921317636520422,20771653705703804437322370594912744,1715373783883671450399036329908337187911991492507646644163313951608279799822407062660905220607]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 980273933258804717715284764759935032328432203698913038121304123035903080989675778649832884433636136354750064221864713974752276641857853306506709510628956307187761180236562949430706826352076475208445665839385070204353375770174878911464996056832555962168439731057630287576926538100430292748769730420697372948958011587227847022470829515375633195283759178120431304892160560103892507363849016605077979761252936906241369535774591426782604260386269924640079257047226420289917972302034719649391479295539702166326217483540891231447372704231007769279662145408436119405516503758379169355087124289194619098073864490825977902744714681745053508145833943618802271505151038500456424457119946122301851381293539826376226270233319963040930605710926732251810745953118535254859081529544767191948634162130948724948654451495448538392384373891827972173961802191451436199274311986290100251985707343808042511834492900617139545069737794099525963411212794956882351809532997527855713187422345564560781510255167970304115632084724757132114971982177375247291984186015362227494407682970955243781687633540728320612523460746806199273135555227444689774341304096711991152034396738347138441974486471929677879146510710565194419706496544366612039285526436351053736544959729813968856585192534871583405119019050063934422952161734657324292458991836778688302379797121618705204063844748871132501488417454695619743141140619312466088496063629778688805092382253951841582660748996969808956724952429483319147351851637755511333035839157413159610518023174292447223660726754458298579580317037020196837847578464383354159523876468785172456801307366025387186231133688024928179779959484808501157919994356903722642743020882241204265312541059107547307820935494846325805434978094509808958097112748487272491569566792393092874062960929491082421706517483407079000966468680201913504438656276184395309346671302548401209042722833630646126599011706223627907583626371942085515535588688294005306574344479445092077547686803084746333499301923461028977993512932344683658619869299412533359990518396503692714765508600987215115973028607494422955126591946281821576975095328799322314703329634859356599330674627257214576308273126986099598186283875401486903555950208662010737691824703396589441828153554365301295167853776581972977663489690449543698430200876491616087674850380696500297279604327278281895961322558408981896272857396016670450204745215117695210548302135720934454181008436744977881991719445579041643324027042504413265405850844367899000953299144565249897546167001119700788854610959818838881230099578663251800588712755888651836773519066620796262511910347373652658234880692093427797634681584001417805773915475225680994721602152529587249703646179866681450493990493221770467023586562847158502226058023395513430937121657985473897959913285198284216)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51428197168708526472168545897637213026522689172651064198871570,93547345693347827313425197458194068534743196776979,3451287889560045558661159177753550448610054124037884091967051867798113,3783299521304600310704133356135,11419370059213562260360335786233821295642950249,270832296386564773354945142,149556162207236700313818019885481998967,2416691098189592370070018865784,2535592586705766480247299553913,170160738040809432349077397434900298362,291385511113582564570315387,304685909207006681147390590,291386101679666081696856704,1393956766030548583309242237247358872074885,62478746394136387097333625545495722631,11062215086874450453636130345384943965616781962,170160737931882800068621463201317796493,162183098188616975388143654111007881873,16950254234509363286650684925469420134482000531,162184071793820941010116706114607102613,162184964378319172772461361541666585245,278086146560290307428072094,1143455502731183456435861761287048111644763196685433521,15416493386689754228425211498805938,2693845784153945568554172955316,4129919104789592549397148613301,1045427857994480340232307688251654090603191,162183098000436789904368345338230094521,19797533475160657814029516395657916,70157654437044080700433655393844610705089325447870,1393956765137993804100312750860609145027275,127614163670260012812997849763612900044,16949611783395188794495026658153098056706210514,459410703171459715525688022,281713513864487812422712023,153541412285613834478348480810370218716,2416739461568921667099473132253,19797969280830551067170644640676574,19797899911457505734579183186623201,19797899945311118176718737043897060,766340587027835479669379238698518558727291910986054373,170161387157184809810617472643763550950,25475914766627096899858909533485808,421299791206206917126335986273261640980693453946587592964111776497,1045471064151890058146764542398777581681396,68302468633620555693655387490267070788376840359877465552337657,680643165433878291637018535608583059192573,658863766021016652439493640068185622985471,162185370026511245805869840486692305664,3763492480381408793662777604866,1901701994708388323206026902275,25151356591633120091309050243627781,83085512609118574784699723400453339910,696982703574187849833224090367023396141833,1238086333625290016694536682251,257529537037775644066331404,34156746505225290970793193033644894,93547345720604977406296996612628786395891207420908,8564509849893042432369527083070680216254626801,282921849910806418164825074,11240882415898820316137430968196377881628523510,10304702158946406833266715662990328,2317695794469326177630551030777,1901694739825431200318865030138,236630168525242201011784164345737690107,272039156062756743654947836,304684285785520988621421565,37192905966452840250366,304684285785468187633433599]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 25151935587248772539547787242899042427263246528279262051443454163096572835380206949277711311229068610357408064489534939076720784351948915587947142921903207225435288047191871499486541751272910605771117251777948795750223944976328638016941054726749949565204494185719049493155581716822315990105777645553140675257607155945255510660506583250183887075667999151008342763743102435264774840972390836820818204356837413439350075078192957181920070640162191195185642731144385409793199571611749879866182365240110580417516663969767352937210877463412748647422945925827006905576104098594540226790331930110988190186285399065341808050257855740176127613961462058082511032901166685592702783496193213229796994130214346505579110850736454975251531597818109067185120423776231895119383683714017653210895039788133783529929803199933868779399683085910432291583087527923022735217233021001357074782736404306281709607691994522886064306765307831166228170991364313310412541245319498338445866252144154419795150794653102537881972092575052565906485955272073542243224169719318876320761203432857381806197340752624520915818786234696579814906729157853310090182595248654159666857849598321749121266616497395530832460209768720811591926395461028698575798893936720502979876427660867818527072157016684789354073862404569446364939728897021229051232447888393592068404238908615425983744975637205404263459492254808331418733366752055441389446476851756137275773083871205782963242562503345172974683567033713640743896298959805009432513215190992890548403491140370894908357215525348159912785446107992461747046654890866408201565870887774774957134889358793046620468578670193081861859470050715740913263179822979940135103771925918676299268001987929839912644150833600467438592510708047711742808484749167872701642296863240899782180675946010347338378777474949369607358623469581533323261234091530820558258146578639210758537399148792288452637427582475014204815532566821894044445486730984349006156145208809322311478494594077657734540121471209510204303015604163011801194891551810612110059399722855909129811739747114548443963454982480686855614815763711353386762720849024460460842450079694693808727124089283155616428848742933653733367905965207480597844250532613121108285208176560801140530681463106712462155499869083319803363288588702175055038771992707750467237765030116598451774339029293385150345249798976030390588607836167639811580519909682075408875428714083108663380675962560462305803612913636723376232723747566490492070007711742159190889318946354430252451997487790401849366644548603635913014396034349437428129539313991885244605356908448264347416603220596922536845970921908062957109827600108023142348654295403068963689185676657521881480336238843630398555014809469879666014906478248117429962794073705077316920488709417594683056959378199412857332399071904692566908452106273709825608236849669378777089729412858652288529870417026999367821155336359201628279205733149335299260558623079162067713267520000136476941482743496301349351331987425410080627943721638580518467050292879802915378751068500362868490492629237422484706455487038485694315825260262448103713621813692216906681277426902779490927395337758910566159444214845)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [20771544752475598870049586455526401,19311191453972050033440985976945666,20771544757314843923370255388261379,20771544757311302148508103154351108,20771524945434970303965188069538821,20771544757314844211635815912061958,286549217142820971910413319,232139881000296830157077512,232139881108383221213969417,308311357635548745169910794,308311358410205264472980491,308311358338147670435052556,281713809012392991775538190,232139881108508578425093135,288967954225904319668960272,281709381793815301483150353,281713514026667976542927890,272039155990699149617019923,170161387157165462127364893001437690900,272039155828466208938671125,288967659384281298372672534,232139881108455801866959895,232139881000369410810067992,37192905946661630950427,20771544714997275148517595599092764,18256070323517890667673397472803870,304684285785505571028778015,170159439808144518242739642991279881248,9342799277788475936881546679734475055307186261464381668386,20284737207797876982277407463848995,162184964348563874342280047457881570340,170160332352994814249219490052401282087,11240904197958393258210020288417544820120534056,170160494651914738939493887918433385513,754365042254652460246615996019052315536574943866567722,2495973667679122206547114376235,286547593829342485469871149,20771515041914656020911993760267310,11419206705730752618904156228476586174057561135,304685908342177009932188720,170160494612300657682253632730604518450,1393953442635971234255861840186426110524467,170159439788338685211413163183260974133,286549217611371267902946360,170160332115310326706426404691116440633,281711300255198967276518459,163513867845643279289289134292768668732,11419206703736585868947532676568262677182299197,421299791206060250686926495940159088772036958815421581926184434750,162184639830041654480621563963454274624,281713514260855157166193735,1328616569487701233505252158358749165141071,162184639830041651381370361614226701397,11151712112845908795969853706225105007651339397,162184964348592895055781237046336568511,93547479541409722202240892071704663916888353324473,162184964378319172034213272031303056828,162184396282638648837956982831558180286,162183098000440417124458964003361668545,295011108070923909943049666,1328619228187190665770298213200332681395653,1361292982525135342608057955099587144334791,2773092081736095763897082101193,3451287889560854818085711595214773297348396178998779385100822721248723,1339513580597145970206311195424099762453972,51428197168718026678858783132592958952252784401710575317335514,232140471170096582067502555,11419370059878176040375346660902856042341219806,11419353725659787281042113844080647904636616159,104508518465452480920612734015632680148686273723874,80427705813112384330992875984885956067,6964234460794819238041802235358240446922477626059955715558,4248712981639218249496684772840,232139437827973541248024041,11240817057755103466392471987203005883161656814,13827725268220773033545479928693613296663969265,1328617898715766343064653407192881602903544,23041728536384761556603573106818554,42188542457519939317858477375507540728645291088038041523301792972761185791]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4728018633296994087092648371276914810248571174254490997984216703287082958018077127760033439078520343873232994889848302741717990245035205213397134053737010378039039944602718176131081076737442169267153299392843485645894675464800718470547703580055187850063346969362422765872759902214376435568914773782009043761838168035535874118168140498465100311191399274693647919664685407208729079665873753416497809194614074386467015580648249781077182090285166383592771008592083674991428551133020848664180592454536171296312144492625360985711857591631400085211021511438487051806926952082253022481763087201267175525674438864643024434936672206824367686920477853950016602347249729376456273786420180632750849987532393505875429011204861423357395705675674441624406490202143145162457995654722126419022391992442066243213513052099928556352301777577625444024203144103050976806704942619713289257913705253799896997070905915462208198721541174460707610433227967443504323908827792279941823617901678312847007977830034475339220511463092842551918062853599961628920353876329061213911745123391144936060621473703748797502748880189043554013939199214481181277604372833461096825881670548003546895163204320752147316536233478412274778094469536423485923531952146001719546786194231248253779678444699784463844707124669534828069660381708732494006573680954464713205240076749554708919337477316577308884986003887204429252369814457694828216430011254702773816841081484735931729817060420578477881831115410183633091716196693525986350104825206083993975298681524458921775885365558260293089594996295593541739937060064811936709589830471290253450687867154403118412600639971716677476015352078426268258392869079574069379676024124310624135282925304647414187678891621566680488934902961685722817496537570471618055689274050556967621277911348039346561155986858051237497724463823902771110091847954355218867126567187682537279225591335620025724840535415650923763830451941624369628002889119423093480936639340450145717774058247269341657367770137418490872404172907711781710923335644997155859527112903847779428835938446971145084589276118551797651297492766852223947607368833909683422541808895116861724748961713543812390880973667004127494255877367478466879840593675518794543384946657214244327868539840461423808349422422614431218795190594748165385648155415094900423276407966124873511324201978798998855005768621150673325256548423928984770951608800086021837353575868065685460944803490008043226452739029565550171470233654455333145571555615084537303508546137282577528367332002294207617160620731844142512067606454547626348834511499332933659198249938653745046906360075698038509807043103931364662314450943563453705374179189165617480246756211311089800401441994110054195047849850772068508589105011894964869203627909757594253310794549009797958336591791278964946018950919727260949677593736183021797504499104757966254317273544073778131248880227491509080535976888497028051590731352673139990086508770681588973087608534196271944148612308198604436446910981790970526296933633091826827783421826188172204088423730894092886921668358902844567694196592730223527188785475121580852469279159147721767991748276484010088878057286416898082619977241220564329005804438620524045290394)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [76740512034488952141418406791144581120182030544107210550328838,34156746505225290970793199476391431,7356553326199199464149581998926380889080499465769812377096,33507808469375222360948313726893579,3451287889560045558661159177737214899938306639333894570829045620981281,19797533475160214785915977588948515,6277856099696801733616320342846467064862420748363635801675,162184396332182851500184553888617086540,33650320221073265671800,170160332353023828468890241152594230906,162184396332181639475113787487749684863,93547345693347827719083319648354170812940671696837,5136291139883402941132926378805233087214690336215255462713580040667101,28272977364397042977439204000681844106520103944407653885675169021036511231]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 646448115009711122033217603628046503038171510906358804128534805833788115579341131682948905480831856926574113419849476718267545425981840339232633194503013888405212394861334871090454837642507679983168407466432822933023810554278821772631096226352208496818254654662407591521397899355363450841634646481423386418402451227336095024528188595485364363182665046984126023929102904001594380560072942944377516231569882157885431220245588859228624534222051560503943388803746150727177392731190046386406746174796726168843742315947616991084290372229938526856595926350107139316415790024799416909945033169772403241745218840502177358567927310561251748905019270357019976770733880751217550926214916486817775179542285495290388589730030901528357029745897422535170874261044518938209571898728729193495169227500052077490270321033545238272143050845595766514978638943506834518622998586056346889408371086304998927182747167254126185072683487280907863516990349535609758894817029493487756294761424801523410784060971450127087657009718368587415973861576858546058317523193651484292963696398693207974215450361599638012891319585686664966931524412618443939262027237604073543066348625218420558006975067716538241798334713946534741830391932732421378334322061898191679069940556965044814703187200749685775353160898136253368885545020841814409950425796594870964371318973074618493117415047912440843399808210146659327761178345690676815377230988300992366183929324612767859513127476658862236824963493699708797746000073916726487056833049433322659323972761185509097398158589549413713861896687049989578752099264138083328715165738907596248273850373567953331833359945610309603074455510696916654861894660345847800867601830407332145979920351766996309584838561230377614103090637219008543783070292176626017611311683291450629722314783966781845779264058616834199582618460061890692595676005439994612349003229602333721907191030729586922024118545018917771042486679265184126232939010046101180497004809373735714308396028510250993462683243374257172653454959192153798927774114609016498661647669439472294068465228388442165202364200206474311548910938883049670984364351984764378357850288307297424582101665313231306741228179822806433631383985854586563208584363899176366042883186638022610977503342145861055099169359154702485054972411737876937732958263820798255657187112524587735825702586516715131320948111090724021350851426289442425207156621248027623962358058377106949248528472154873979325050994854762691416319456106179651764884556932830889681479940581589885355830852835067428947023344235876120158050299895128706041333235741198749312880043498046640201897260368511185999108968628655867444440865297229992534584095589240359066021222465497546246158551832431436447815522033213933242674457515581297811379620696806383537049534744989)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [295011698492808666714128406,11419353722332498451345848855725579516311945240,75731663545176750080986001413318334134322173650631269834080300,3723874771756359779454902059057,93547345693347827313425193817839788079991327998003,62275127071137032863268180610379656541836125289880735668158517,1901701996184650253465426477110,75532071649232427530670786448960449170429531791327425862582330,766339855919905407333511074612926880137095356584214587,11419353722332498451345848854716720420538466365,93547345693347827313425215592082785944442577535038,766339855920046965462439654418780889840256228772462655,766339855920079632569664064517318150438566617051742272,766339855919905401351579237384579426384102972881551425,6277856099697292518814670790820584901235285412960923467842,93547345693347827313425193829647145450041315868739,766339855920025187390956714357118643569570236901277764,766339855919905401351579187862140969657608083610714181,6277856099697292518816664632814262275044641123551343984710,510157840966754573215892935560230146390721538374793080579153641543,93547345693369095772664070374909660969639844167752,421299791206159037603418241532231696095665382237014922473107275849,421299791206060251783320365551814040295690460898216042232317657162,51428197168720585377301448512297421309307656893158697707946059,421299791206159036507113476897391143461247291263675816340710408269,766339855920079653175050867661652363107112860362129486,19797533475160214875998965252636765,231612009686297532106578692546259889640737115627710145483431397931315306086504,508975922770943280405495913,89161101040109386980005182463397820671971471409261,20771524907955908298270913392033904,19960179036431415664606924358303858,3723869935610143257401710395507,28885518618802798897955009057833076,1372146124567043428439913637485483140726901,628634169093869416629670396280809416492875013344576255728156590200,37044521275773773955193,37045295905904797958266,36454928037952054378619,37045007675528646246524,36454639807575902666877,232141947360030813906288766,288967363929986208823787647,272041222350294582015574144,272041222278236987977646209,288961608239590436782489730,288967954225796567529439363,2535588957566403742007214227588,20284846157406093997267266570305669,20771663611646397776527830770794630,20771663611648759500205618924372103,20771663611648758959769265593401480,766339855919905407333186546147283001536403426197291145,295011993694783429874466955,1045430517748625375835326268994460822290573,51428197168708526695181457023863883441470268715408880923754638,2069044407152732944269426957560816620159120,170159439837829687019821323638917185682,2278081713507107726824723988630,766339855919905401351579187755743543879246760903622807,766339855919905401351579187755743543951304354941550744,766339855919905401351579187831906018233053768848425113,766339855919905401351579187755742363017370479404761243,93547345693347827313425193817839715980612895359132,766339855919905401351579187831910593530006998292021405,470665731591033636582793354755301008982831947936813196512858947742,93547345693347827313425193817839373691648052084895,766339855919905401351579187755741182425749759845712032,93547345693347827313425193817839373691648052347041,93547345693347827313425193817839373682851422257314,766339855919905401351579187755740149209914454024241315,421299791206060248860004711623996818287737231113451833220564926629,62275127071135569042298903214926710400714255191494074668204198,63078596093265064180069884261097301605495818617470842294943911,421299791206060248860004711640616468670436090019715851555464724648,7700023937166145529793687043590982826667067116766878417065,510157840966742581594512615136674987193450878541837891214873772202,460792704247106400329863539659956419175097793761757258856641740971,467374722476391224498483416390186145713587229878557294084649173164,421299791206060248860004711641281244927590870059569626340534304941,3855693673193747550886243162155425865587359325962035034754262975955118,28272950391275893216552211232090789980609172641260217355589200112224092335,231612009605332117229995714419867319126079592202856620233406681013240978129073,7700023937166145529793687043590909081453984666666492936370,28272950391275893216552211232893927181167064702576734206203322274840985779,628634169093869416629670396280809416492875009950375361558761881780,28272950391275893216552211231377166134255868142563333949099708845570703542,3451287890364789647012574178202458679955987667593426153764213821587639,51428197168708526472168543901280141103317032823150519784489144,51428197168708526472168543901280141063421742834014226297438393,169108721881586477770085201005266330986146470946481269548909178944121489778486361377620154,28272950391275893216552211232760106357812103262038729856514507601640997051,28272950391275893216552211232581689517821940773147686562814458842556547260,231612009605332117229995714419867319126077596819191819712657297332615791952061,4179213033199555228422247343199677384406895066573993672694125065715902,86178330479488049390985589338501147586500119968443419125727423,3451287889560045558661158597727257021218498629534629707374811870445760,17364500589850803720671400609572236404529196362487125056056581064509620880082293440705,421299791206060248860004782438624865715125322184313302103154933956,23192907447607118742750397391044043736002859621972231487334063036485424492831010078917,421299791206060248860004711639284562832036893702475370545474584774,5675490073226415737026266680529266889471351601047864620993322008101063,510157840966742581594512615136679611602654805454022496326966165704,170160332352983931555767761564621357267,170159439530814513534167307791238185172,162184396074658677609023145083697905880,127611729563191437644693633708683575520,170159439827955185648764571277189988577,20771663593512510482167651903750371,1393962746663955000162317698488627068158183,1361291652080036498548589014460705500315889,18256298154056833310127556474716402,166173297392877715749373352952719229171,1393948789769840802224903720781174861218041,20771277309066981083965932227805437,156864482245372813378133347904114802944,303474916703537449356247300,3451287889560045558661158597727242396465062336340042095981329285431560,6277856099697515357462673322707725726287700231643716305170,3451287889560045558661158597765375958771699487918473435298098282676693,421299791206171011320645143182583412980764858889933624994750710234,730412125474487719631550083414974964159387706588053980,89161636372334344318027206968328911909324411814365,842214023493506884694554069748447187590928143680153277540106285531220346494299443260534313003649401274866,15543218853374570986892328399944024682537294639074450697298523661001079897716637483514,3451287889560045558661159177737214901155855377441010896582316175311359]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2365770232194831811324520270632200293449767370421541176447530004759581231094766364971061254224019035444919253059533141406968265222231543742774564675310286687602283529835175937153747175237982528830406465909276726170021498283695480625024620342276466022165553992121562833309697012059926686772679515644199535568876583721347697735645643782085612691438139712793270505696973246892352936378939086358458148033832100892601993297984811966037135790253721350649598053279846624764457298232535982623912002246426046342790278132645600308158127040207151090214916119869342274232254389971331613849242310547149128165715011627758070376319277012287128066487934512182871966221670406819338894009354219976285837960177736389285245549263641199858326888489917074703125239578196160414695126759065878783556624345534926639656745784098702737632862269929751708511953317062374449604175176188726029490608441114468135466916380012633257119640784795976415792283666555714535129457292633281249496970196279912110675754542121595704395332898511957483041127504560953970391045425619029499446133681702219579607203708041884170377837255244940114198075608443280422028640380520688098439166094425276151226400751237305818418791413474616752054013436309788382027435655456056333037507279740353551155550387472439476080365278461648725434259654498444913807728462338315465398113939247310352710923920802495435522683216754284333457493405751044519934078052945665571821008441361096570209128704911312192505445539704080087574833895675611105619165419331140682293104730727037589614227549640681262083526803726587742805641842606044853601733409046169564292741866831985521133489532697591619507711926133613907281124168438250816641425695981114397900305411729232713171331976518859610930540366784612848075108831216603472990842175410493412106695126474126481866266988093682906724859495936760277816951904832660108175523693698399972404475013777291955423757253488652643526771581655093763202950529838446439939578016659434909345834953959297671502615372486854004063300076493512283037414616347427732400624705948529114786820272253097127901359740943733963714552871183385635046300565112550853928832778015832180533098182808963541018137514859426591620294099799426604402177897140743701423515806141131498712877128997898154530991808882368355368870509367205605291567697636461337791116350957448828267074665142050649800666700978195478913747503448349635743271066232286298707705529410245020022867085880637685658392814396955538091536332157203868004604045637307783165583511906739507693264086725939284417908932565696116861450512950077760301540703626620482693615678286591619360633356960148395995586990532653311480785741140785186088291415361327548610340104466632839862098230406313053954609931905000147040821157456485941801144029345047821878159555370264978968177053600325090484138256132860628265659067835904122557474309313366573316398608502886896471476413065434843453924622032530505424489417111182558084498337404760636991097332129194352879068940356577461936240519634532624162113871500118551880954138430654217685892544109231615477270394039339382114966388961639934819042785302832358191084593653039505893506419762146420004046405509611233066053019891384456911580324435835522398766818474756265960520760049211878972392129121178275515475901274248580170037896652624660960180967753695041008466209970074438279523400702379699722527084920360364768910844680441125233884335358703449937363413316229552147197)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6277856099695865047872136706728953793155842472373304345171,1328614572643603886973264890157706681664086,421299791206060248860004711641280757793208262334642218345970844252,51428197168708526739782947421168518654297947803461749398487648,1897365582686880714222358077664776404583863271203753654618349240697804164573217405,421299791206060248860004711639286915799530889558574409453113492095,20446570575221150336921907344884353,3451287889561124564242591352447865310272646904786126924754900113867499,3451287889560854746238655810289318089661323267414008565222668302599071,3451287889560045558661158597727236414939150636115549519453443492266913,93547345693347827313425193817839715980612895294422,766339855919905401351579187831915020262187132735374304,51428197168722045808366890956640051465023097073664862769300451,2416735827411846400026222412772,15543218853375013130034126323585515512616711925489462892584049597493308416142225621997,21156333203986869577074627301232950677914537529920049819999645843898136918080809123820185757187895520238418976915915218535423]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 429267913767957832588651286412093219663468619228176821340278875992545893041622274053543222673738320301780398776833670546860698379997425029548330524059294742959303838083348781662659388391659019192088315634160263555309174677148020521817169171698163134574586225961120005889501533374471404827042840728912132059773046277123981234647094483246743058978056762062928090308199878326833031709312154729261956383413489205433294434097639246334859639336507615619617529945036773582085250524218242391415187789127099441117115542827823440215769020964429692697265507132674131166166822045698883782978050358821388576297333663768394945739744100741722119995072732255365763374901955815529249392514928761932641724210675052292849723661414796600286561359459606088854947785226679158857401833315969584596973056632198633567827630076938427491408056771230807467991229307426519793786991319352811621247735222711050985603287671071243418214249328031794853869889522928143100833300769261777252299185132660097778096431430239607910795845587891486713377176863865925283448299199164086133407120173967612969588450082338812431079433577965422399825122507530781520962124804190453931565810284505677943195193722060961994662846056724530684180491219274412844982821421013309286454120587612015990108387617781738004363280840950584532611602700523448524338992276294827130400792682444216034269248673001629106900162177384097184305087043579570272248068880432362307950570582462124128706966014173566183096279524036498190930112264526371780339753873039775529303010223112760009770174984999327361120752743522401977737582671111777493126699281735119111997272540832141005273608637228984837553393814073271050544772460198105700777432926182638595300656090543138305580661503196985640674462614275031296346840087416326733397177110303166649640487510348957217671858429751033917636307280846475531073556366803359891642467854074553001725695927222480445928704017237824100841163122654066734282831549513218171950021649404816128536933299583678396041198246480547712898661032627171567385397840992541145552377697320271368808169553387982702860312769300534648362064530181947896844385253084704168787173270842887677266067065697785592989573034056916812560333745731929773418584389592276577102076875140143254215111482130228227613814768070868720639757373488634275154239532511865189335518257140008908264885074951766838602274403813578645501430465572414549019243298590233523952195623582343840642852088909527275218536345659829231244451115754740082382945139891176585395425116606849336025703184666846881531069411390550456523019819351269983701612326531320997920140785355725496662411360340165142826538662905664453561404339323893645002628762387236166537230227463242945587530150993410425996412371891039512950858389614562715211141906407995516405088506562179152070034046163976322415812672532011164949111878118104448021412301337069744164797)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [766339855919905401351579187831915020262154147386541322,766339855919905401351579187831915020262184933712119062,93547345693347827313425193824923734132058120701373,766339855920079632569664064511268945106800315334575552,421299791206168006106832891294759885480286727033343833695293720001,28272950391275893363674785447988009692795256746049110485275471208724219341,6277856099695865075095392703108384205030915753928001766901,15543218858804755285633328314048284791614953810147313039366269792383129416034916681209,15543218853376007062430689695488075105945731409712849480525896371504402919961754781183]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 998104587112002630300667621086098737676914075462676942383229657289946223070820538790100917008317920269064053097422570732048235912070612683534638784476827377422730154282291511629836439878919683864645186286980326960354442523921607324690481865258780760839114405797511838425898973582454291997964660935144750750723500872311985192853458029794325464656077637817901349754419948166037922420909590068828414576530500552858491007063095357250237490512918598010955997443197722193734285545013457936114592884523951822524415540600597836198714070062361414897018392948180869476689762785335893873986473880215050604530293393626469306822839299187453210093615611062592157821142400375923925112936267365227963992929528546245669841368105205048466915758886102487765807878661968648177141185519561954567176556339451900920121978336633064082447679070445315085653075519620626165602261109162365300403259786083445315179506979739423272680959745977456827003369437299359880173214099674255846159717782952904007767854403147378120206551530969308697498823063878428787454054734482314161207223293969438882349649656237893162806253337303109905195516010877768901933794413482311678857135906960050250424988300238746051554971468239480220270826797124763562908829825077626500816184034126153823653456773551526476922706522566854466480924484544986215725244529442099307708581038533213968401638986766185476937453795061003373186502434279289481015454333128424585732856377839730425332549036993786970830626120528217430348197620835441506873007939917179194018079405002451408991777097688026759003345684364435346877066688003590571304115828461453813214971940957332084924739406607372874046389471270481279971683064049795693049175884970729071420794261059604598746500434960030972012680216598401296529740436735426464581849789024375046002245863707407624306619946130760002113154431773653729416422569124087770546833539983020780614352199002541096978517757149453267227298290824063442739461129376456252514382064002980085058624623088841781273751292434878416021772850617289210902825791088094885628638495914581908365905156268481482353863442232362995479526372431026224467707898201835686672719026190288676778285497766758496058413147857549004549298753494723450479734321345085709257352441919738321274534382244096710012461122281717788857097049584017125077613464337659312659123387652254938045582583997213438312115654010810173375196429188733867411426797028485059926970744130395468726453383736405063057235220899480276820320031171001703134171049654225285518001228358431651371103817400504839437053969564748237980733621581694734705595938330735138270621940892960516332546041511642863664750520193095093453302215311258846054984501113024827518657090912243205607492421233798856401530329337199821291285591203703752265922499892590127092934213534640236956686298616235212281293444715995414233337750940508)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [11419353722332498451345848855581464328236091177,93547345693347827313425193827432995729240885217101,11151701203204131238094530465388331189246379855,766339855920150425259688931289994282138992379685685231,93547345693369095772664070374909661011423165073392,93547345693377735754676287621957493691140832937982,91354736343782463162182381694201012866381449807871]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 351577885817655379400651033075310564850198285004059384525452368706803811852336034683691111085477049836627871055596079019915233520615249941179936348015983639845605667509946448799352086716949699095403644482778323931118548336160312778239601313434223550793152934937841506901559122874713961754495021248323885003966850287405547749166694457157057273262776876805504528319874783890209522655038425383315105164483692533062087832026675751381222318404753308826565651330465374951532472813397042380742437353349811851606184807118266157795626922249651531950509580944013997944280007233165133956608184588240979580890289007820168431825706111397020942674535490539584788001352660572241226094409117553389018891549670070634882276714960559061392418901096404578217589550739784373482574300486104366071766978687200027753115796424285525290977067710350158409990581905391992029445828902310065954683984510690550410938045794488301096137588884362680799150232733101412320678828878886082965946157366496276682472214151647406138899991779554161054069018375416025502876663981816443746890691708764174968904552258461383622187340441543842964790075718669793799960886160731049976661821170729417997419041624118248830530033372884241216210463333530431159589654170606772780230071091272330082695030666154208245502938242907412070886515681367496475469452183720166046476468603669692974893993129224781267704753655161691606722335600155703399040482792316227154217271552511108240129906147943864508850073642926227397824981407315769988957459403697687569481361197103156010764347753331654343890641140265254155593533203917801301988930968119909904840059403033569341888646774211240531474462353455717143515258289178947981839220644734033983833136216559798537689609323361221091311225720060543918342511861646249498683654918558430285455886317281189998277570600375901747130390230012187325329281050546330936261587424940516967873800539973789075274174113523486908550104288420757392425571431372793569159678406600357309141254523154285491845013180222581484054146426378948992657256903352080704816293398631803176915950515605521425884613199991771674058082279996341798607849299084478531037167833807682011853486068314109181739992099079627836210173679732524338109568943847361752717176097245038498147419632744326878890820239773098489999258329722366296459168680289332103362247826912567759776468527264960669207210835195744310152270231936199197006389150462755062284060597839529642866036674914441077044990728004023645105390861859081187226569460764506365512760038574691459494491299471070694317746329449911717752848153432478990674861777709374177396772777566148857019064973715110761862306881888400121303247096358953453463312548688362460935841091921762318569143196609138193780999861745434735669686770755378923686841849918493104975666436777613952426488177389849255085508785865612135258164814910130688988414204167533187488404189937965)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1393964077433166314861553815273037160696140]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 333 s28 18432 (Replay.Compact.unpack 333 18432 2034416775777234997989731084700007761825742477416100328161380774269450685617942808567001274172329467211681766685006425591277686655277003637389893556024695811779173926951304825215531155269093634218911349002661119306675039927756936731883927530588003822826622853891950571510233700950602941150792938972087945125826980395710511940834826718990073120802697838617304078655627841191866196634401058193818459610320171179424391182877309025141771968170141872837695231293193349175431367726825895317666149958143937628799004587196302874900102057361450859814600786976393145281628092376570383810742777242564537504864291077174733492753889108429335925494016347067715052538279647349901231726197722663649298225293184197149418402879973202741544670495976918363468845270718299798546265832596384916934353728416904024156558807030708489742433650887031283177181165511854473084775165399232267571104755374864633067783207985535571139915058577859538773277422745359392682976527925712625483596157762674635239767617109781735234933800603717250143540490988045809291711225069153343665078953028983050325688552973483545907803518506445710392571891221479600118214966768093412584675701762216059440077769570791083993905065676495877053979615287146724531269956188249671498338140855906346599879489094218706081985960061565689071211294000565166862491367866260809743692757015169285633656222224911984013533462848563361315521588742150778837753290376013842227432567766169460191996560496370197089436266457231166109291529717898218504715364322017282162683611463339438665616685852404570673531710591407970304563576921132181126503030056703066741729905420647539982880151631921842452490649488077668976833591294258275729241764863242493469972290275018461111063119982915673611921031440520477294873032196219228010480480414060516764851818360637904364888098764544171223073489740048370152878267224489)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 123057364367684911793103801040466008739671719387351407768520911020727772119040 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))) 18764
  rw [show get s29 18764 = 123057364367684911793103801040466008739671719387351407768520911020727772119040 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (123057364367684911793103801040466008739671719387351407768520911020727772119040 : Nat).testBit i → i=29 ∨ i=40 ∨ i=64 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=244 ∨ i=252 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (123057364367684911793103801040466008739671719387351407768520911020727772119040 : Nat) < 2^k := lt_of_lt_of_le (show (123057364367684911793103801040466008739671719387351407768520911020727772119040 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (123057364367684911793103801040466008739671719387351407768520911020727772119040 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=64 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=244 ∨ i.val=252 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
