import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 81922811273347) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 7231862348606289805445))) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 84122371432581) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 24740957888517)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 7527046286980976582794)))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 46731190509587) (leaf 46731190509573))))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 87421443301523) (leaf 118207768879251))) (.fork (leaf 118208171548823) (.fork (leaf 7896026205551422750854) (leaf 1253401)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 119307817394327)) (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 50029725442067))))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043492070650799079562)))) (.fork (.fork (leaf 8043618171440365453450) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470673))))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 53330676293663)) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 8265006124671624773776)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (leaf 98417499201667) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 55528357404707) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (.fork (leaf 99517413499043) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 96218610196643)) (.fork (leaf 127004935774371) (.fork (leaf 127005338443943) (leaf 8486322021408760414342)))) (.fork (.fork (leaf 8486322024707295297670) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 58826892337187) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633913990596238000266) (leaf 1417261)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125925) (leaf 6936768500368374268044))))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488437388)) (.fork (leaf 105015240155303) (.fork (leaf 131403519221927) (leaf 131403384971407)))) (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 62125695688749) (leaf 62126769446959)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62126769446929)))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 132503030800529) (leaf 8855301943827497320592)) (.fork (leaf 92484965266054652776169490) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (leaf 133602810945683) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (leaf 1482805) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1515577)))) (.fork (.fork (leaf 66524816023607) (leaf 101716973658265)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 68723570745373))) (.fork (leaf 103916399665325) (.fork (leaf 139100906021045) (leaf 139100906021037)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 105015911243935))))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588483047582) (leaf 35738356228145)))) (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 125908377182341) (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)) (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134))))) (.fork (.fork (.fork (leaf 14430052551) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729796874311)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (leaf 128106595147973) (.fork (leaf 119311039013063) (leaf 114912455614601)))))) (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 114912724082885)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 43435743043599)) (.fork (leaf 1712209) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 63227757764691) (leaf 63227623530515)))) (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 48933972369429)))))) (.fork (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 121510330671253))) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526426865737) (leaf 119311441764505))) (.fork (leaf 123709622509721) (.fork (leaf 123709622493337) (leaf 119311307448473)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 1810525)))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (leaf 123709890928845) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (leaf 9298167940976811278492) (.fork (leaf 9298154428528259072156) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 53332690034719) (leaf 53332690001951)) (.fork (leaf 69825498701855) (.fork (leaf 123710025195679) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929469984315408416) (leaf 123709622460577)))) (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228831637603)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 61029942616135) (leaf 61029808365639))) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863)))))) (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 1908841)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642341) (leaf 66528037642313)))) (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 1925227) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411765419)))) (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478765))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 139104396091627)))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 139104127639725) (.fork (leaf 132507057823949) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))) (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (leaf 1957999) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 132507192090799)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 131407411994799)))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192107185) (.fork (leaf 132507057856721) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (leaf 7986896979) (leaf 8255332435)) (.fork (leaf 7718330451) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16846315747))) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))))) (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 139104664576213))))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377399) (leaf 140204310421735))) (.fork (leaf 140204310421719) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 139105067229419)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9335178535360133824700)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 9445881521099734106334)))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 3162371)))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (.fork (leaf 3260675) (leaf 3285391))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (leaf 3211529) (.fork (leaf 3211535) (leaf 3326223))) (.fork (leaf 3457297) (.fork (leaf 3391773) (leaf 3490077)))))) (.fork (.fork (.fork (.fork (leaf 3522845) (leaf 3195179)) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3277107) (.fork (leaf 3350935) (leaf 3408193))))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (leaf 3227973) (.fork (leaf 3162439) (leaf 3211591))) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3211601) (.fork (leaf 3342673) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (leaf 3408225)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3359083) (leaf 3375473)) (.fork (leaf 3408241) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3359091) (.fork (leaf 3252619) (leaf 3424633))) (.fork (leaf 3449251) (.fork (leaf 3187075) (leaf 3219847)))))) (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138823) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (leaf 12483354682) (.fork (leaf 17046757502) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 12483387450) (leaf 17046790270)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (leaf 95668115193886)) (.fork (leaf 100066161770526) (.fork (leaf 139648580960286) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 102265856147496) (leaf 125355600674856)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 125355869110316)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 138550008840236) (leaf 100067235512366))) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 138550143057966)))))) (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (.fork (leaf 13893025846) (leaf 116560447045686)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926))) (.fork (leaf 138550679928886) (.fork (leaf 139650191573046) (leaf 125356808634426))))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [12, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩,⟨(m.lowC 24 0 [25, 26, 28, 16, 8] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 27, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 6 1 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 24 3 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 56 0 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 26 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨(m.pairC 26 0 61 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,39464374274,43759341571,39464439812,43759407109,43759800328,327691245096970,327692318838795,362876690927628,362878838411277,332092513292302,393666775060496,94567933251602,367281180872723,376077273894932,376077810765845,393669996810262,57720213528,178140481753114,230919187501083,178140479787036,459649822396445,477242008440862,477244156055584,459649820430369,512430675628066,512426378563619,58794086438,63089053735,55033827368,63089512489,63086891050,459650896138285,486039175204910,521223547293743,521227842523185,486039173369906,521223545458739,21206896695,477245765029945,486042931925050,490440978436155,481642737930300,244119770468413,244119233466430,525629111111743,512434432610369,525628572143682,525630184984643,521231599505476,525629646016581,31947657286,31410196552,31409672265,33021464650,33020285005,26577834062,66311589968,67385331793,65774129234,65773604947,65772556372,66311000150,66310475863,67384741976,67384217689,67383169114,60941766747,60940718172,56645750877,274910391472223,266113224183904,266113223659617,274909317206114,274909316681827,257312835670116,556418656276582,538822176313447,538822175264872,538817880297577,279308438048874,560817241297004,560817240772717,279309511921774,274910928015471,274910927491184,556420268134514,556420267085939,560818313597044,552017925607541,552013630640246,33945864616760112255097,295012731564574974149791868,27451673835331179581569,295005647204103767823323268,23909610725211147210887,4026765451,36780085389,38390698127,40538181777,44833149075,4026896533,7248122007,38390829213,411265941475490,398071264546979,398071264022692,411265404080293,411265403556006,391706724319651455163306151,33650680691584670011560,31289353326164871090345,33650536567599693697194,33650680691583862575275,191337842970798,186939257491631,472847183614128,481643276636337,468448598134962,472846644646067,481642737668276,226526510551221,235322603573430,222127925072055,503637265715386,508035312226491,516831405248700,2525699939344351588937154498749,220050179073383096072573118,2079954478262363281442927644876,170161711527151807254271022972762591503,110876397841,114094936338,473913975381508598435877139,23041778044314926414897535674814741,2367220645020199975997378334998,295012731600610359648588056,2060145022143449308805405741337,2139382855178826834701491671322,116241895707,116243075357,2060145021258005580073207730462,295010370147117758516138272,291386101679666085457367332,126291426936989628764777006963582243111,113023684905,102284431658,1862087914042038434918423728428,478750269027835068952154413,484784271504135513069195567,2198811231504886504404969623859,113022505268,27747218134252147839286,2535609513438380717716632736055,470287788290532664729211195,470277161668759962972721471,67797605706495997883648211980384342339,102283776324,461828407236833154376339783,111948763467,37783526058004213338445,102286004559,111950074192,3525797111177821447951515521363,2228539926482603772240298643796,284125610047548079492993366,2357267556681259363553881133399,1881880445346907620353327534424,302259054439693164347756892,2535609513438380695726400180574,309522645611292299977789792,1733320387077744297390018793825,302266581756288516842918242,37192671561571062813028,29856974740725743986936139547644261,696982703330798953933988280747377105998186,30830530399284500837764638853992811,308312391481982579375968620,3773395991840173693417729036653,70456386216624323759461067773664432497,23041728506159402222755218484400498,111946928499,115170382196,3367340786149004507199608328565,30992789678531565930457468298039671,70457359891139638563532955323616924028,2416735828444972180940004954494,114097164671,37635771961429442105730,227305210955793596409876868,28558900523671824005096054492926342,102283252104,3773352469772257303688145932681,3763492480381408725488492253580,25962752021863695313034906650448269,25962752096817538850997489246409103,111947452816,30551087072691007295889,162184964378319173067663356096038965650,3763492480381408776077034000787,27747218134218052374933,2476177510334501825987165655446,114094018967,302259497341767517918794136,2416716485041508486718147039641,37339633152170875228571,295005647150053978173772188,295005647150034184015810973,23041728506159402222755220095013278,297428516934256594264887712,37192743713720954687911,4576057476125528490,29856974733472189105270564448539051,26861378024972473799085,37487062721259958669743,220050178208687569570337200,16772098722737419833344466591986353492928369073,23909772878986988360114,32321614270791040504244,24339961183164980600127593654915509,302259497323733320948093366,696982703574187872805471228394173193687479,3773395996563116707419159269816,3763492480676610709047746138553,470287197922664710911758779,459410703171527897864081853,2416724952245188739340851319233,2416724951802412891149093474754,18986494603094205367022817596182979,168830049533276938649208300056080060868,168831428945128099163115377104409891269,159526751795472829087719522888234865094,20690504207054356540342052564275655,18661936430518818157554754066878920,168830130712437795253382493791621779913,152878826756471169056552590804285952458,160190878817406362739896945893925753293,30108185147923100733902,32173968282603196322255,32174472685761461817808,33945288098829181194705,27451890065298370400722,34535655962384952005075,30108185147923906335188,31584104822205691007445,285340291935891636538872279,406215605132538870822867416,360275538129070279925764569,319167042423477278177628634,308303831273901293110202843,253902021312832249476518364,406215605402765844656951773,406213243949297436000260574,1257898213499540007081870234079,3763491271455481050856539722208,3723878398533908730530352501217,236630168396478300677392952305434890722,10385831787687244639828752843969001,3961478251380684828893663269354,493257378863210619048628715,4090301394983969988251246465517,4090301396164705704361229619695,113023029744,105504936433,475112864947218479671546355,475123491568991181428036085,106579530230,109798986231,109799903736,18986494603094205673267592257376761,18986494603094205529152404181520890,18986494603094205276950825048773115,18986494603094205817382780333232636,18986494603094205421066013124628989,18986494603094205961497968409088510,18986494603094205312979622067737087]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 19453153168224781921006434592742578618793911199031286710126900954544784471551097502374647830489321705464282966702375350750903495964688457941965073330768009842071958598936817982113677328593692144928108654077795747292776905869646622521761625460528759461446923926828781645754972489812125238801793322229043476379027816815248875725979913947353874563593804694758140733821303376808210116167009520459850923448639805974878029382517083859726260571469723174981743951800164293583080090943658718704562850393361484630069057230705114724802730846040681544896068096679398030124571986184379147861097162376765122633125236805740642246192025218345173596264920309417848387811319770311028260006226738988237146032725630219675987057172061362405784413159432284923344454896596409303134083960948920434987820433672245610143298421302242528781535466457379484791767011706816657098077447827519469081805717546075338720612389263767179096367855053689978112233700966538897927084892578382617277652619353603926402530198032547149684878125154959372918942609357802470008944754410690742241436378794106374363221678106725710956095356373584579242813338455181028391672442160484469316371783817828112753087564910252657932605839644960783174417708677536514048342636323821518223173051457843445251698766827434656714210770626904109610450873622108266307440026839001062290765728128424531157811325599878313023250319033127405358763900199897183667476996867493975338290589312778064802912181894447261387642182872181595515461217681303781162133687072440693647120669192645687066057505847760058823345228825840698815292787663134896285540118929714980697336553894188510531398052250316914647457022855663645030908433586292081605202066409953999064400668640376494151104688012840299914777282643916488947337550654528099961368955650087122176010360342041320547585052494001497467229312398914744662861806228220744276585423464339714567134238082798705841810188533814117805777875560866808562659813542316393382244795350770390441664574033151871708280283905977796511353684011010337915546688097217736945565851788669083696122382117663730273080383845056883800807915235046096418109870082315291890872815480888483654830289480935514283947804456233879950833546133836186886028939027193991416527205171755657726117336396935003594223162205325598813696775177135656820366283393656282798549514815839031923404913294429064834387720611922459745098031798888174737489339223329178961289586489599574153573503724825186862719004741065737895286156037628038783315857563704663259199647299579121082776973966676617094533574684449811350525113128770675266382578584016497662274498459342126023122440444828247620409951500504982523305347975526150970738056616256489926737193114741598142035063901176832566171755313420172842373150072625663575990461641561791751176648649006615763374303239652578748551275925327400489138941431960338720666871066522976314360258198150259138295260329115772698574161097987324548376497674282212395250249898733773739943655617656116974282282346183980277919608411401630674074417853722773555940522008924643384157048927343762255575487399873226038540935516581289187800772370950261420019586307657747985533745780909549651662637285717676078322096981460880137814186986140101574994322854218612232056975399659007565712757102352689125506019084397441997012521953826107419649775674920326826022108814486838791916964865016588672524968369519732590294819497148932830520840774839421275374545998116012410495149417550505187223122180704354698665916632175509845234856694339186860371375360286549347256990484852126397744062562356317711982204368272210169539049199419926886313987968449963098121561500371906851244361108514185791289773217355872041923250713241263422052567824012197400755596724120847045822018499658419398237326309668588134346662786840431068761731583190627220024597105675095132677395589209055555561143005022424857694059845375400572365830873358655628682752647836636647498258286800914702239826677957783634033900398888946831943439310131189464242625779429555910497836559642218600925218412432779580485551644849739501472569390217939646573060357644795487605851760022348443678701127260196317272997238579049298419048578901683994503184153360594796191212690609681621418229731186868976507393403214002719981289079810)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [18986494603094205060654895485096448,155537363788552572563183294210625016322,30255578934535570723331,34682797512225863111172,4863988760683450887,1802651073611387459984517009930,1802651071545352123729047228944,32470161148247404024338,35420883269812655395354,2228560484715782065343349690909,1802636564730466494974699278878,18661936430518818752029904879784479,2416750342639167902335458447905,3819512132756705827,155536227805250083629961080395519529508,20447046011897116604632826269274662,25680461966938727682601,37192960029468036305452,167502525477800362327216208234809528879,27156778182317086839345,308303831273901288814613050,2238410805652363463629657444923,388084079814264776556417596,295012731564508993519981117,411048357058066173695496767,2228558066273847025726294823489,82961168328381060406225802022406666109332215435674762870919752,304684285551311819914482249,102285611594,10304702164988673919436088834691661,2416730997464582686614689026638,2535592584787124932813792481871,154873642315713040821554934496783798874,4107742508908417627,275661947511497510402855517,93546855044315598027371612670498745038501817651806,706468344150095530475018634024699866786712925371142757,2416724951802412882353000190566,1018245814719640580326383838387067753894506,89162127075863596989935071033858099925090331038316,144902403838970759008202095724251091565,32764840562511371801199,2357267556533577324573147828848,309522645611320887280112241,309522645467170511610942068,28042438110221288936054,227305653569584767202824824,272040040677724198036312697,25680714168521618854523,35420883505112438837887,14929656121781454110424799922885250,3763492480381156550297638572675,37192905966481298559621,29856974740725743986936139279143558,10616189293870044434405005771679375957904102023,309518217960349246998614664,1822460533715284624886612660877,2287990063768852693607158780559,273244834714925284021342864,37634727000958949560979,3763488853161210035830299431573,10304672454430092956116870290117270,152879475833192567167138325913099080350,93546364357133193924914615215670294878551348646563,20365421138231644363140675460993701,23909772878988867474086,2387033729982806295956517425832,32617663014660034663081,3763492480381408725489834431147,9099727734657777387757919479279273503690101422,2337456890013122232409830593202,3763491271455481086042254512825,26860891581219151319741,696981374102783336583550101968689448751806,229723357652873638582653636,25962752060549764298615998326018761,26860891581219151319757,120972892153072682377504250757920887503,3763492480381156539303864472272,295005647150023188899533522,2387032521352242679496432882388,2535609513438380717715827430101,549962108707949380422198944963818795700956,479958309151519384916857565,272040631477986096472167141,766340585823448219688199226702712255119014098234020584,302267762492004611255800553,285334093019179959473771242,295005647204103770776638190,284125314881608709078586097,257528356446190115056554738,67797524626382444011397843746247807732,168166896057047665307485022645793886966,34978125583382422360823,256319134469677043489346297,33060384707474399073019,1260165177169609706096111527340017896493736958324052733,470299004127119853364122367,27894846130026611872513,2268149173217337386396398392066,243021246520722781740602116,308312391481989175639511813,33797822254624552358677,276871759909884328860095254,273244834714931881091109655,13382069657230765027853973417681252509699937049,15416473566350498960768513977291548,37192960029470452224798,30698553024673011176224,37488323869908681134881,680645826161727554313344410589044968657699,26861720371111921390372,18905483822639405971010778801410854,37635645810052944597799,35421856282648058958632,37340461887071689806633,160191041225242043215804017610386608940,120972892063934954919858797819310412589,308303831273890294772241198,295004614078322860752016175,272040041236183747312161584,459410555597559907776631601,291384329711228145885451060,264782796915679820830970677,1881896165367509749794790806326,2971186667866548685143282324279,2812711000024906160495431029560,3783298311641415384663353430842,3723878398533908750318340182843,2812711000024906160493820416828,85080896432395979681468193672747455293,249922448552422045979533735536020296510,1023691663359497750948041213714282748482367,23041728506159402204740819974918976,760327965589458708569364386023983048948617736000312167,69429669242944700874521540306972281583921260073848,8118456822332903153371197981636610525114176383,295005056854243619468120960,6277772268692207878754488464434574966771146875470411764665,20770990093669941934125653364577220,211586961295173613380834245,3451241802978400963748359829498337102584622405963114253076049181545471]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 184369822019983614999973211164296083056751577876613764119785320399369520240190454385302516841162023690283730133247588115828381537106579488874453805152716809348883149218604695174144448312361074737385084132208273532499330072378439494590685366352302561890782297151420664050461769034019849750910960950866617002329716528134800946889457107229721349937178764135026360395560840894137798952156361931566285934246097086860600439076239853791068217655730135267154137518159662645131332584945783022997191492507186179014467524509488334106488051408818430347427483220638558203769261833385396820051962083717510395983662070134233662188080354365887099337798566605822675163307795912624727916694623468222148325620670942326043068426972634772031083392284522821188493414630785059560787313095126408806941989412119473590718939712320815724213783455979989718733186846240547687533537915679451314130457400384936186511259681213421229039340787128450411693578223052967867845566296688921685615894668562672003913793146807677685088702237664710425211239904563450922693811534170444806275500612495390768132513466108010086010116403931587366047386772467859162873477624022165192882563798422834478370232791331898150291350887825482035931737267667300427913598491525927365159847787348034334190937960022750639607915280806346440360075334459668920750507008107047006576962214989827414680678136488755560870968316485619806015391090237215017248062145226305343412494992125116411432275499404071279165315486971593583981464910093566135346274852724714284585122021877046268300311109875277321899895235547402692846728560370713680991289404388795098898710459031099869134696916555162787279642516280717088087447780399486062141609058504621909996668767302272236459404354661006261972542394605562374047859057308587826362589760041702216855632997664801374199219831800907133647006521291577441832066372661251308690761652083094864216481870279398489780651230563244040581266406277083616067999426067581254095360323710705510572911467754785242456551896601118348783966024765919153524228839563404444670689955792696522708464562374874321664949613542437378072319238866781963346249607651323938555008182908537945424471916998276539371458659933144672024478315132269147229203963029028632753568685133700332327456767575837254431220017065436442726017196214886741084494721091812206865065149614631301618839979665151170733052677982391302294453704328900160512072666328829327800574538761871997370692618123327628515470645342035509507187551587850049750579175613684060885227686226648822606494923395410312171295057124832104719006652898482663591326609531399063602659947557865401808087708530673547070001308528185717844078309422404184757678705105083918430086557708769001773174133992840408968480062387263397621143829496239761001925693886270188157731582954983026972352437262467075834242819978026108395158505001616912175563301457042361768832622318013118334424566940189553337984283109548424172219631730329558489722306602237258254489133369049506745557460242210880046880663824534265423911959395314973777953781535894700180865816488998045834450998509442342456682935114276217130000414758472876771564607654023073067699507712911671154672703091407281263291726338500574915873902114157146420506346958879919505279608337804107417231393252842511599824167484972383337651220736581208897583064356421716287927028903569800616716886896647118237096906078941233208039460419770677649392517257817002514519858638634826532831208968848940707182149643453829616743503739135421964077143958391848455632299781612505485452930231292153709009659502785473262152084000210402083804296587152082702)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [276871612173769171545461762,276871612173775768615228419,2228535090779325331316591236183,721436678276593152429916836617142150405930279845434611,766314276831162193614118360905044610849256396678927826,281713808976379604833342934,220049293773782746894964183,279289906552890390252819942,28272586382633964035529749639883957490618656097519767312492733889926436351]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 353086608089250213121492997213636838147991375079459439037862896730583782948088653254806263970948175446547268975997246009668657245620234862311313086860907243188701798453199740875705383259904753877099961616259928572892445531923420052460827073102957275625415712393691211645265912981771167964204236341050062331620951083556255703775080336162236357253729812307916078966617133762310608247876512214243256946454065107043472880315065048789546558965278355775296416462574325354643387760810707799176938776401286336707504846832170475973569546579926011564586763114436130377941256208228562859692561254022429339262642546990706369446513696649084784943978777272407895100019337222272015478208655637516203282378399173890689486901536530857102055097025291415170065390759761118088533448123656987315484737028074454975186386982228485159002583296806661247884831324778101176586166970812541177686187695069881305456596674031663962708255007159135873677858039732024797602423816871679364585902893091478214585897354751706105450851239833809944985042030039024533273179365328915161266682872369348392629711291778485400821585001160706806099891256087273891084897818610825716301351338283507757070649930656256075589940238509299155636743430215005778616683075179674801519946118172037765667661849848465107563256614920031601263746419421529070959933528823346402904570601255929293441052555878164206080944014685946491065915491622248843701446946335872077275984172304093368168401172978581153586744507945649220486988329734071336770256192175470928185571721079030248332587888920768319875067028983706673327774699833393477977417987059856915215052711364161829964868736049998918085522419928406191550347342409040876430073853744194316061452360789116905034680687805182666204001609151157666194634665784176300027058432579401286974334189452801589647514104216735325126503113002135804388847941622696502899352038116331034225887447961742842832465878203893138570048541018871888637708127960818664995479587321274180887615357362811222102705801340811825466637559965686088749802141439776005217433999838868936562695783029496428602989579650219991208923823955472792343632318726849563127354029494344167789969968540186115659658767142337676582553828948763198901211305807721916805283511984533480508548434008831965166202994881147373692730194596236323786185301627425343510989455071855133513793706558429922354718656990777429167772641772223834818745648487310583523434310420421955808339280578670552929864745377509760390418914948988113725985953310301865345276173034022029927770602650458120202486833507052410610255361418701165138926171746849199547724530619398934582647423409503578608820094177649485204900236715496676320291659988674748586968752775682847907326568930811824871079994164562701890496026478315618118586632793621625876497445744919782816493600712997964954137462284687815463552232088570143203269048784161217824855157657316)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [149556162444942948226234209606048028223,6277775261847561165114762207055083006097255917237489112673,430393531643407235837728356,19797890041790804217986280237176423,1822466577016127052733388953192,25975898278440523241069,3763492480381246611295070230126,276871169560024181851690607,290175846847588086878770800,252572792570564107244555602068406965876,276871759909884336914470517,696981373372557189079511717144487114217083,227305210955813391914636924,276871169560024183193867902,28558900518836120726630940724336257,253902021709162212166833794,3525789855851890215112350799493,66503721834292113136683163677715235417592713844358,679629943005958498125533136349962422611624328276731557497498900104,261208067964331974060517604687639352969,258549611972762142314709990567078663818,266524979947471637552132832928760731275,263201909958058918699210711627149907596,258549611972811713144047386916168701581,261208067964381544889855001036729390734,10323434764320369284335941026970310185964971963315646568080,66503721856072843075654409252374150076143212041873,66503721856080819417283830644874828429859152402066,430406665797251917004543640,2416686261453242200233012401821,2416686261453242209030447601316,33059159596418252838572,28558900518836120564490359022720687,78929296081119725874214799703896669306022040213177,162180582872692704464125499089056634562,67237193746821277706045008043798410239314161866436,162180582872703585534407842293876463303,31436566948994058131150,3763492480381408787072150279893,307094018911567442941351640,304676167236309387572975344,51426480585127757013735714023551028468759268914015212879648500,295009337021345646195939073,27747164064665387046679,34831578539479455078168,247857392611126455057880857,295004613916182279050860314,84046380679798444078120907456591979992800030398235,81121816146050486520846666633397734690081073829660,10304702158946406058651975116920605,88066000766185687552480081385053857012530772907806,8337320540799701992137297491442565876424989214456290678559,680645826567266807663659115866879775741728,991022561887881589846446813238782393620258,8337320540799835796608488675181415090734625104625326561060,2268149173217337386396398950181,303466651949645713753872173,290169057346870850738755375,2060145019782139935793348876080,26860891581219151320881,28558900523671824005096063351297842,309522350427358332196886394,93547479530511382513916703518059491156768396711814,766314276831254754407957920016228059326751686934828950,1372178030014690700431265479841058195183517,304684285605361614123308965,220049884069593105600747434,3525793483662492838916586084268,20447016290455841378974566117939118,295005647204103772118816687,295005056854223827994548145,1219692974476195613832425644657871460046771,81853548197512646098876070337838983211500058875834,6179752438378217063619942238347877883922267428826447124414,1897355631031148885071580253643697178963977031604358543753973902099823764758763478,2521057822779411042593951416334813894125250345552741872133176826959852,421296776922161041333643001493505383720951684854205119898223286266,224887063087577519332562939,8337542070472736591579871984142615485672364256978415523839]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 465005913328472202138056721621750140944337185502838642935622240608109642712813208610348728092810862814921668945944661538711648192201542170589667059262397857442328323731009896073437524277425683788886509476056911131263849045350850985876512770001009606492725389077411165473900820351959328270148290271357461436849688505363946566263127531275508056047646189710075967083818974970484657208422941533393457588254102976978757055787315581547421342157784228028114373741941292034360584224497531920069032609317568527456167654727043095563129251597239928713611420991454265433857834946003594071155752508836557606030844611099228822815818316311115238525662462567175522616285484240995615722645858621636737947188413742210364903869932208223677947013774757834596634431391298679759966000753303754745016879874257019786425692309632723174434443460609465983788632940446456268394337424649968841628057511528865767213891965501390742463769843238789932675108095983314563516845117019114063077920086298368466261773963074145292604945260183145987654427671151574599290278055406208741345455422110617234457421253047472407981361061574544880301333413301334448098745751109034134828730721417765721169420516649977671903930621017267865060913708279359962571260339038044310484459621772868459317288117677424841016991102091426561331207619435631877749544003718978556062736407639046803079549623168336199432528162727815641981537294198637712801160282703483932743478953954128268521119666819847517530247112976629262817390128608652288135032249071313384375445852370838858829884158652492590631764290755445783898361731340008326347390176210737152706300523225961004466643757025823251465341265334362638310429697761243464223947991665334424668172975550300345833712021985581497706820455946515704866908760559488022186552823607154273344862867959154394105089450397368018110984976374882982630871265602490511886450269134337421580195046677185613544495725068956091649294357634523369321095030411321096642527130724878208300907790151900166845626479184426419244594594798492515314852441113571808349302618098226709952560944857703731470998852077105666862123211136369317401151746286713178646149588964766769080600981414503380792170034051065229402210253419027385649289679081497533228894106548926586796227036438902151088925787524302470280497784037276236908623814051337431255462285156099539240922498265404947972378270913929766658810154284777672123518478975793549298842991468909189292278859836772450722285653820730164508313937163255340671512510012449492622064675006898791715007200057471908584510328492964235638583389268399277620074233865728471146999736272449135352322516355810210120826885935331761585096658251474330189773585676070172668728426433972956860001952308174632922768363099113587594240967808989881808708194946383008643648929608077198474859247550694274686843392648218912264447388475204765040496574415661202565733334540802222074115917209780760548738416469802987392628351460914269696706360269506079960048403787644649155254804923514573255858361321192496249862314725428954372451599176463880086541397401182943753870956705861630863871861048355621912848381611023582916590540314564886111771930668859053299344132997419398060884503632653721499244758925096155959113706624930498028304021330686525587462621149261136773497814696555210726715903160025644646828628491914987643769918849257463092214779008)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [77467705033883779764953499147470566240156832634938,3367348036162021218834153347131,170161630605527214537054098459386222702,51427829214130986490836103675732748768571964196165736691832985,33797804220431612352666,275656339322847180016228510,673538885160850949533191503506502749783932123693750433,162181069660441220266041654547444439208,273244834823031467629713661,51428246052918102012605577146124133652669908493206970631625150,275661947511468912363215295,220050179217498284953639360,419653080979312239105942095558844276857147700296601658263162624454,3451274715078244499042748672697748570411409105770379857462404840331736,573444380825548396400731434774471038925199419390066030724806582741626254451490158134381832504676463843819,104176327359775046941658209516625354567888893500434947554949783146858363658996650483584733783943715327]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 59898287150006741837080365756382627853119132013612863713323147072139066174640372768571222782250027153655662499179546918261969053067469237116810303504690041226050501121001996218628437720788946566661986096543715252774106809069478115349207718360976519207832483223091053869143486062886701341108248771152692364507248417469977711914757921759253039233200380518575804950602095779945611424825484268859874743027115969444567234272519743568845700462799245574405210194752939030719459869193382023215673779035755685455218506559619561941117953231580306559526647495091710909051992212832226043272693734689119709219861157292817517714428883976620560621585292043001643276296174267247148167170737663999737377696291157537705504953473066787191401491715132723583349693600490856634812256494964488600651635468254827287496758225652070663099661047898780287797796205126582946956425145697458696896487054794235041811500230604419958028554768243616923159540759376152608595555541774260905647337929360508633823662254621234300457457059746684238633343083379098041606344980728437594365851245134159791054108555398221224129925431422558867298284873368395010265896030178999568726414039250316456060927421847447450817684635089854424063624040402214014620783752088042116708452213504310859997512910745115017852916709547353062121147280081271629547614439824434749194755701464140891220543498849795840626987869795871397579883725089757549317416568976682129611843603942138404087932823704310228841931108491584015648350577225839511803128851648185861536402864153464813901812475774674200079949728673769271180151771785867532604824760014042600641005213818859294101142787114515200773960617113010203615796328501653649432076386412817543672268611539599582189062762589481024850529595675194555443546681635380562646249709579809641036902629151067574379071699610993546454130192552913311860902827313100499191387295273783939183897015128209059430917534809429201785955088354502071916107874154899897369705186553212419849635303911296149717573049552982962077434720155859822974905791900266371234994029354497714999357185285383127764818455593241378507241542049383117766935419923042368533483753784364071361139460750199471538879268236910198527012215439591569678355144012225773527187607190028780324205652728187322982512685225262412635513649316115387123871590563948286405662603154511306080652080276322515558723608742767360673032931571711337480466633958796898267821408605970596460487093462955064272407331216689858855678315721350738983980830512363948423811992744966533420510965152555758109718686039024138026479878958129510185458497253984376114212411198167900544694022385195005419042825742771892252254014251787518515270047939088878947999483851561858078194926666585593056748933003219933993588226495441957824795602717144493571188567996095401032351505587074068591641274116642042538197629393886336533157)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1822459324789465032247671527965,270826244233001599571368723,766317930629993128205280555634704598529348816109214489,473909547334149812540021533,272040779556425413203630885,257527913670269359289572137,766314276831178529163681930227443698022408291913472816,169491742507619843845198029228286024497,15335353838710646004561783750531891,14767386932968116696206451462773556,30107896884559181421365,1023690333726299483150966111276882816539446,14767386928132118269842755411123001,14767268085888346873336365095197498,14767347326137463002673636210776892,15173045030979020879051674678074176,1285030515078456469102121309226169311566659,31885750483927242927309277915913029,31561231930268816200526121895336774,37192905966481294400328,1246919554759578440048530158893109635062604,1116250461085670991224287503940012278684493,19797741476888418943878138688871247,167502525002367304874716382547309665105,5811896626924136228993497457460907401552240594792350128978,1018247145570447027908331914697823244131155,31561231930274276959273072199506773,31561231930274867327149821036108631,990982679368269732852039161718379963521883,10080927850303806418253039868814580287570058076,270826244899466171747703646,712440403520580845622685921411182312211545875678010207,18661936430518818211597949595327331,3486190280671449630952771197796,83085918475215906520521124225817156455,2278068411928566641021048101739,270826244305052593585822575,1344942146433688958298882933911973724461942,2525695108216388159634749987734,3451269781979781791051417148739835475178297249123440552403710958803870,15879459185294083261562702769874759899877088161,32174923050122514111398,162181069660441220266041654547444439976,8118130109384703392234985750887577237122587562,143573987278221692486536657732689763245,15416493386689754228425211498797998,2693845784153945568554172947376,275667556979220712499289009,1159803280900402294818411637006050524961714,264786191116534402437979062,459410703171459715525680057,12667977631526557293215257875106992236052224956,9278101017173960950597389185588695659926297536,26861594224124881771458,8118130113372874216858269185153720647564434372,8118130109384784521873399324335388130445695944,85080734083962077393206224299293121483,220047818034256850130508755,1260184910118091694441276199176831056424439026592553941,120974433685535666799036558971871468502,16958124870363124071047277217356760,232139881090439204602026969,1393954771863798615799453336787997838580698,1295952120962572553406128546040588313336795,14767347318880366147994122343291868,20690424957130144271066034308160477,18905493683845397565705544592563166,19392271514333923099595816681905119,14767347326141004777639144685607904,18256238722053138919272470418332641,18256238699078088110348698071636962,19392330997112058615863227484773347,14767347318883908085089217403460580,1225137494375419201804398870619161555147749,10884048715311810342165015088109796265945766886,1263255766827695813455123735332400299154407,10170087241720206099468037551102592767086205928,19229883491732654900982863810141161,18905325324000054753988158311668715,10348536794679528953308173507605873325057121260,11419359170842272340773411267727904893157809134,66503721861525336963361627398622086248290861587439,1246936169947256556636614824138824983813106,224887063087577519332563955,66506398326669417275332429376212851135994928700409,3723878398829110705295391988730,10170130833089985606741027953115414088396315643,2938950161362055220743755794520129300511488234551344871372909159259135]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 21224936177454966469460123077142518710256359627502106104239930490791295810517676925167385219320885381172108633525771780592312104658390261271108333296730328604277175022350745370873167165036518142605185514536221645434495213535451759306289298721648172379737303725354059084442038143157345607136871837986653002254898105850357812469415957418157671042755192001037048891296810281810600818171753420599855964695378058597297180729886929489592185290170444676925084896039896795343570029798798215021132751141318805292006723287640298001555841854808117434464811427308115677071325100014735287581174076288114588335130173694774807355879520915468971096108151223460243688555202602799790355892886275441278217457177373892791784551718747498749389907990067410524402562979808279648627292085237907587584202860841250644828954875033668926714053065496051338885962469489340781758274563724039485284889201210212585861946569058892747126839121105420999691481968042503858487652159822938556637166714145966786352741767852063978224946311241032786062588680802264308090124375383379574860457014764273319596311125664036197200765453735893084321477272656794262644007977235086401208177461623383070161503592346691896690707166176048587781422703251967789897579236015285761793238880514089289512096286565993565286066690558739515743544075048595623441461265770208850581275792400783008072461647339454307872320522317246158832947906901749822564693826947114358384655725469091252037386856009822365413313075639872784798882409904078796406778824397123044527585498014245052775917748581317843574641015322909527938498960913184900667622201608918705440419999311183217549985399277757028701504110403711845297739038471400385112812049581941765350797228690594537686552423641955293167285486028565951968009635525130692351361947444420130945975366340856788170540159871920709945618614339882832065591776872680478008994318804056234696097835785998579687296383980939595254445477415080609878773641251373013010666843962903134580128238108756856818152847848701500235465230158856685321863537203675471345019178851721191976608888303041094103365917497259274455490658436678463386209863635310689423359896744784433573325285488387294815292069963733814944622484254853063866767922047594061235226866823372745601964437146511874291037588146328061747687255485994229389983717354525084119006794641484502778389886037216816574030422583151944795808726690744162219505415440195758786647949568973765530573551867694021045017471482033822380767000454571959141801100337071782319576869309675837737174664237910022627709122564390422289390545330678483192150889544979070881703573296114849497700572450645813997205375203177184023393961842347661464277217774022511729503619952848437983664878014133336468919452358402473535592377297912208408823784886106931401612844831756563498431444053283561873912321509253269171409155765837894765204653768939985657130490768808746102237265359074761274053146600969927808452856436419728203311704095374008543121602896164399787281085165005966501218348494538540237851864002790109954933583005688364298182562080384834080935311130802095008161766420454103853320724666336466456179307677798229348228147992470303865828165198997273744895920022816458554167709207576976646722372773969192228920094724995536792650199173218105399503036820244128481958215833773901192157817948561419887420383017661421584350924465885367374939375620229118828009085237805663530796789)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [14767386924503865575999276838591493,124297584992829850032735703365343124503,51427510455058486385937229589500160063991942065326472733563930,6277676487720903787925426372784731303100219099924239653915,2104868621569245863121502425164643424378488066728499141401050426900021151732997149,28272680706241980393173893253248611328017219107832235014063724107710503994,256319134397599661195828283,6277733361326414340949059129045802199641755896157557398590,421294366735803943382888779256083429097221123453607434571192638528,8118456826320911986129636128487632914466872385,2486009694874040979285677481026,2446448806352971854172592577603,2446429463539858020105797278788,15497613115538974014432963699973189,19392271514333923189687600438615110,18256377388262500446559851322842183,1361292982038288152414793133192667157273673,1393962748367726922055876356686549507415114,1393962748367885378380904885361736595315788,6277676487720903689922108748190177672065252358470440492113,766317930629993126211194856061736033137061339195153491,3451189146832566646243991278208351265738857048267534079639666446736473,4314012754481752826942406494895160930532198685539241099160220437748827,6277676487720903787925426372784731303100219099924239653980,51426725802375786284573304233416526424719967875696894539635805,1246918889983311359986183553878619909299311,1897340247424972279519376197717126936949550273047975301145939883996848353750981804,15543011324998991150068594840785068404545351618215233835682229012593099781955774225824,168162514511834927087427090529700847013,51426725787409643607677640860546752887512435082319374616272374,38483109224442662788727139902091464645645580141082748785624562351167854171094012349754744057861694436741416394239]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2241345311525138937228612220085721879658174168716677447895556942011427614689469662127104287262812477984608248153908833156754927261087581573740107248480512242224927829929992557929889089683279235092885499054125234593518000292674947736645857244902812354629770675375179240542051916057304652080213602536021327363684626993322288643378807226827258059672093571411595262003652338240435336220393941332309183690000301152421422524127024297233133546081320434973430503511131206917630595074716821167334297148249689795185688798653509005950711656276484906725110839092184859811669274206780320949641709381162463839966200444982468193276790838793768698259935579583860316964108316819380853230582361507103516293405026590237272004653673679814895835513206182080617927334535890527530708694540047339277481129295732472917236769295937243600907999602935173546370991078114377662903494875551782406636307284950681541248755502136238312603264547696299899735394126784742876204825236964546678108405037956165061550025496509296020894978648803820587353491189015933678267385968653831479048216742125405830690347909074982945384688223311575501110031362995956663887957389146565287314407493278909739408376278646251811922600624535531347710149269742445320564923949291487203163491392441561068378486972744948694901833266445818050857155063916044470523499751049055631324981906735264813488165041065707473859591220372262561826894914365831634476161068509701085927280056814336565167335679564245246677803528833502294237519372827837246027343613443216680883442594233157811003704375704883900715354894552822622971583390957264777021922938133958199890199531428732802056739777932506327478597898203092189935448463886183014948091557316451083506648667603533188464345751054846284767408387969053594575234113912997968632695476617995349688266589836811350412017997712384379925709524194352478781458779642957674128765045302668611121047677152112709730300252181578554676044122964147803958560812229598893935549292652504209694692467621705686214655334551654012830893259814049927029374427460295680392442030812677441679859409666908827245572358529234553990711970297250502002524797976485675917137771372984379639879846511029001589988738378555181709997706091715331258326473107223352573751952781036802108059012773609632806830762279890107582225850322012863132251708319094512145887129177813562910796986102564358293356263795812955569504069910654347011546890882583647389943155098249006214503079130057531417371810356426994731847831297234908809237384018739770944363829609495347537843889629565168260580322738729323828339449730528977891734537154469740145588721912843644709134414940314088438898175177955518200033151522126462657213929117857334481489862089811617470668969956254124223804141731211663056218188010777529556178493416946287144146328562139767279019682899033259688749043288742332052626836671198611589510570963825631085515275736603024766952315597453018248061088461607137519734398252857953952995055165855915862334459102911635142116699203779876227123090955923938143029963754165359474057819305923709529280)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93544669266356582789452497077848636857551432884030]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 319 s7 7680 (Replay.Compact.unpack 319 7680 2673779869589682046651239102609692122013106982534957454465080420935745667918345320903344356544891734448170021645588199300559669063647228081601399633272595336672061403048553304906517717214199426450244387336976695210897731436955095714012584635089845294740411585483386953653720097544644954086270982518833771725689919796895868131741985998734205015435281718334102710575108964667974816689987940911723442858685797740985406210737370056818811589006050279401488473946532087078831621137166530334682801958973738627956834241817610389385448069014942726761774422768366253331206009997611065360494922855837414149241215654339814239712319793158246650729702612485897837675256826706604158359392607314438577758276433362443783981776899271893738299003381388870218872306460766149068753994857642580733636323989986774670333103277183630966067801732693994284446473264780972665237689743229428718323128147856204385839971009233489389542699757262341758738688687129680553355306452256720610563452862995441102069902929662594796279768691037902334211570569792917823314122656564409716110157009763925768529964289019504598355227103936397068446853926567729692053886830244295724781716647695027210621403474653867831071471580983697301139461827743428541666905906219000725423914325474541965051733464392814815818976637656872135228070460412905936442931007512015708135059796214108627350001979170119711161901280931990597996057429031738214457554188096038549122916670350912250023933855519168151965781828783823722636002640014863075825583001995372409447768983434896725420024044410506299205766808406287689191254515209167224717950554425551763637312173243949863616630820977850487760945194420012328404921156906727921993967109083066117558316082636869063018009484648008669911006646467740421245521759264961845249537858455895787090088102457941506664393502004)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857281717422545784133411738438898732245148985862079381504 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 7998
  rw [show get s8 7998 = 115792089237316195429857281717422545784133411738438898732245148985862079381504 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429857281717422545784133411738438898732245148985862079381504 : Nat).testBit i → i=29 ∨ i=40 ∨ i=57 ∨ i=58 ∨ i=65 ∨ i=121 ∨ i=153 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857281717422545784133411738438898732245148985862079381504 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857281717422545784133411738438898732245148985862079381504 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857281717422545784133411738438898732245148985862079381504 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=57 ∨ i.val=58 ∨ i.val=65 ∨ i.val=121 ∨ i.val=153 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
