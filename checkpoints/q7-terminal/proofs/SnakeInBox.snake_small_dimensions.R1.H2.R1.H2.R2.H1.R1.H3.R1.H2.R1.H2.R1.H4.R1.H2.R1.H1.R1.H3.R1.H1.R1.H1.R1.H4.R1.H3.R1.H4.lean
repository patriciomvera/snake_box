import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 20341569134595))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 7379454317793297612932)) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907)))) (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 24740957921293)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 14844950634499))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46731190509587)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436)))) (.fork (.fork (.fork (leaf 1237015) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (leaf 100615582834835))) (.fork (.fork (leaf 118207768879251) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 119307817394325) (leaf 7969714099905612644488))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 32437539397651) (leaf 50031738724379)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (leaf 120407194820755))) (.fork (.fork (leaf 8043618171440365453450) (leaf 18143888236557)) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52228882915351))))) (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 105014166282391) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 35736342749213) (.fork (leaf 53328528793629) (leaf 35736342749209)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (leaf 53330676293661)))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 8265006124671624773784)) (.fork (leaf 1335331) (leaf 21442960056323))))) (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 98417767637123)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 55528088969251) (leaf 55528357404707)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517145063587) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (.fork (leaf 30239321546787) (leaf 56628003282983)) (.fork (leaf 56628540153895) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (.fork (leaf 1384489) (leaf 26940786647049)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 128104447402149) (leaf 6789194545579406164104)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58826892337187) (leaf 58827831877675)))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 129204361732267) (leaf 129204361715875)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707655931444491223180))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026184060971)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61026184060967) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)) (.fork (leaf 131403519221931) (leaf 105015240155303)))) (.fork (.fork (.fork (leaf 131404458762415) (leaf 105015105904807)) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))))) (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (.fork (leaf 62125695688749) (leaf 35737416622121)) (.fork (leaf 62126769446959) (leaf 35737416605737)))) (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030833297) (leaf 8855301943827497320616)) (.fork (leaf 1466419) (leaf 63225878470707)))) (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411))))) (.fork (.fork (.fork (.fork (leaf 101716973625493) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 101717107974313)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 35738222026797))))) (.fork (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064438813) (leaf 68723570860077))) (.fork (.fork (leaf 68723570860061) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705591)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751483038) (leaf 35738221944865)) (.fork (leaf 70922862567473) (leaf 96716463925156082222497824))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 55531042054213)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 125908377247941)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701))) (.fork (.fork (leaf 57729259987013) (leaf 44535120453641)) (.fork (leaf 57729259986953) (leaf 119310502125765))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921925) (leaf 51132727140427))) (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 1695823) (leaf 44535523139655))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 132506252353681)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510599237843) (leaf 117112149942421)) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 119311441748167) (leaf 122610110881991)))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 53332287332377)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 136903762043093)) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411)))))) (.fork (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 139103322218715))) (.fork (.fork (leaf 139103053766869) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701)))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 9298167940976811344076)) (.fork (leaf 8265136760400524181660) (leaf 1826911))) (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911))))) (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 123710025162911)))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699579551) (leaf 8265145767599913156766))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 53332690018385) (leaf 70925010329689)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681061) (leaf 128108474179749)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 61029808136231) (.fork (leaf 128108608643271) (leaf 131407277777095)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 135805189808295))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 57731273498665) (leaf 62129454243881)))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 136904835670185)) (.fork (leaf 8855486620552901755048) (leaf 61030211084363)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722712165) (leaf 68727060930667)) (.fork (leaf 62129722712109) (leaf 59930565189677))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 139104396091627))))) (.fork (.fork (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 69826572574767)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438324327) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315699)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 64329148571733) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69826975260775)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421687) (leaf 135805995376823))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 136905775456473)) (.fork (leaf 136905641238713) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068411)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 9372081034554964132026)))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))))) (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388927)) (.fork (leaf 140203773386943) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3416479))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3326221) (leaf 3211535)))) (.fork (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3227927) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3440925)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159))) (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3211559)))) (.fork (.fork (.fork (leaf 3227943) (leaf 3326247)) (.fork (leaf 3424553) (leaf 3506473))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3359023))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (.fork (leaf 3424567) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3227973)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515))))) (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3244369)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3359067) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3539301)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391851) (leaf 3457387)) (.fork (leaf 3539307) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3252619) (leaf 3449251))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 1138823)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (leaf 11543085063)))) (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14228185172) (leaf 15033171975))))) (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307)))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16912449547))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 95667175669776))) (.fork (.fork (leaf 13892714512) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 138548129792016)))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 138549740404776) (leaf 139649252048936)))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 138550008840236) (leaf 139649520484396)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16912449615) (leaf 16913129596)))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [1, 13, 37] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 45] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)),(m.upC 62 1 [58, 54, 30] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81366276542479,81367350284304,151736094461969,81369497767954,310099059052563,327691245096980,433245435105301,362878838411286,433247582588951,59379802542107,332092513292316,340888606314525,464033908625439,340889143185440,464034445496353,85771840229410,94567933251619,94568470122532,367281180872741,376077273894950,499222576205863,376077810765864,499223113076777,393671070552106,499224186818603,27651248172,19596021805,23354118190,27649085487,55572729905,57720213554,62015180851,53959954484,57720410165,62015377462,62015639607,57718050872,62013018169,178140481753147,230917039886396,178140479787069,230917037920318,477242008440895,512426380529728,477244156055617,512430675628098,477242006474819,512426378563652,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,58794152011,63089119308,63089512525,63086891086,34536232497912903700560,178141555494993,204530908565586,239715280654419,178141553659988,169343313154133,239718501879894,204529832726615,459650894303320,486039175204953,521227842523226,486039173369947,521223545458780,21745864798,25503961184,29798928482,21206896740,56109797478,59867893864,64162861162,55570829420,32174977212080062009453,208931102888046,208930563919983,477245766996080,490440443531377,543217001664626,477245765030003,472846644777076,208932176760949,204533591281782,208931637792887,490441517404280,486042933760121,486042931925114,490440978436219,481642737930364,552013629591677,34536448719079703908478,244119770468479,244119231500416,512434434576513,525629111111810,512434432610435,525628574109828,543222907768965,543220758188166,244120844341383,239722258862216,244120305373321,525630184984714,525629647851659,525629646016652,552017925083277,31947657358,33021399183,31410196624,31409672337,31408623762,33021464723,31946543252,31945494677,33020809366,33020285079,33019236504,26577834137,26576785562,22281818267,66311590044,67385331869,65774129310,65773605023,65772556448,67385397409,66311000226,66310475939,66309427364,67384742053,67383169190,60940718247,56645750952,302267762492004626020765865,274909317206186,274909316681899,257312835670188,556419732115629,547622564827310,547622564303023,547622563254448,556418657849521,556418657325234,556418656276659,538822176313524,538822175264949,538817880297654,279307900653751,279307900129464,279307899080889,560817778692282,547623101763771,547623101239484,547623100190909,560817239724222,543220758712511,543216463745216,279309511921857,274910928015554,274910926442691,279308974526660,279308974002373,279308972953798,270508584964295,270504289997000,560818852565193,556420268658890,556420268134603,560818315169996,560818314645709,379611858025047785011482831,25962752060549764298613802255945937,25962752060549764190503218990452947,33946116849130403926230,35421892403824187412697,25962752021863400147132925538177248,25962752021863252519119547878772961,218841106616742743149580516,309522645737434884140306661,295005647204103767823323368,218841991844292096164040941,25962752021863695240977312612389102,311907879299243541086212336,23909610725211147210993,2416152819,4026765557,6174249206,10469216503,36780085497,38390698235,40538181885,44833149183,3490025729,4026896643,7248122117,11543089415,37853958409,38390829323,41612054797,45907022095,129757137703184,120959970414865,129756063437074,129756062912787,402469848453396,398071264547093,398071264022806,402469311058199,402469310533912,391704363136410020340699417,391706724319651455163306266,394124871286943072905269532,33945864629959086248221,191337842970910,200133935993119,186939257491744,481643276636449,468448598135074,472846644646179,235322603573540,222127925072165,508035851194662,516831944216871,503637265715496,25962752060549764190503219527389482,25962752060549764262585005237047596,110874169645,86178107694,26714110299565811962160,379619974628471217820340530,257527913381994995692802356,276870726549865660946780470,3179184782133857213496648732985,111947911483,110876397885,20203726429766389912307142815322435,114094936388,4209126706414113260082641113413,29856974723800339790458176694391110,461828554846805744978694472,473913975381508598435877193,2476177510334555939557612818762,23041778044314926414897535674814796,2060145022143449308805405741389,116241895758,116243075411,3793203039553154290014651683158,5709682305685905030576451060872606052309700951,36750364204313750999385,461828554846805749273661787,295010370147117758516138333,19797493857452180194914308276293983,19797493857452180284986300823703906,33650536567599694778723,31288614639056880046437,102284235111,110874038632,2436495720376259463441191375209,309521760167592166357209450,28042366043830084112748,30550979072081988686194,309521760131563357258617203,102284431732,3773395991840173693419877044597,696981374102783336584288512231770890441078,113021522295,110337495416,3119763651097492908273139454329,696979375635865440794415236090395668844922,478750269027835068952154491,102285480317,37783490022612003590528,295004909280271238586569091,301050571450086497807700356,308304126367774272855937413,2525627403204806843238224007558,113022505351,27747218134252147839369,2535609513438380717716632736138,37783417958417406103948,309521760131528172886528397,470287788290532664729211279,105505984912,20771653705709708188292620749050259,470277161668759962972721556,67797605706495997883648211980384342424,664302963572076130396118206641637491347868,3070244840157428127491185906077,2535602259293131225968621687198,2535609513438380735319826698655,4549880197891332220594522149683449109445480864,309522645683402684265075105,1881890119114936044387171766690,24015492190628864552925920927945123,27009186215327559356836,309521760077451992008266151,170161387157184808187556202357419348396,111948763565,301056475002715806500065711,20771653702081897369456455469699512,25475914766627096899847914416869817,37783526058004213338555,111950074307,3783299521305122734857978089924,2535602259293131203978389131717,20771653668229170118764887961440710,284130628156466261864092103,301050276302176920407773640,114095002057,2357267556681259363553881133514,1881880445346907620353327534539,309522645665377284733538764,2466266734841771506305476989392,34536232493505190302162,297430878405763610013012435,3169281252668854067275066937812,2436495720376259463441191571927,2466273982050450724810612576728,37634654943360616010203,309522645683349892941976028,309521760131528172617109982,696981374102783336584288512231770889916896,37192671561568915329506,301056916553430933890142692,302266581756288516842918373,37192960000856571285992,37488324078818037895661,37487819638276377055727,307100217846256132972483057,25962752060549764298607202233389555,25475914766626949163754738743677429,29856974740725743986936139547644406,30830530399284500837764638853992951,3109780340941191454815375233528,37783526084399740719609,99062551034,86177976827,30550546517581829673468,2050233034920795848607724900861,301058836456188620449812991]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 23457758251083377738427493828694114436844998145662214017844219090697779497845687775252375133271067191341459055164424063345618691520947768459694910184849837498753336945871021701274810737655793875058809277709482432012243230036099482325555782173462540271834617643405923241850963176592161424063843113267163360810112571442136789326399395678745929782489087322179118556531110601778120252579175714245970507026878002471380068788477420589603972278652155209142256989135265663390543426986922807193379321559757723855233962512384514205959079013283696887281823638198162031746037922975335086478648134773099045220323505703416435341304501830302923208568832384474062711478630677101248033506950801987168635391973478634522128915632191614573537308912163952811270957836011874921256555306884912354509511895421234480878433765245056120753784778724205846970684637172215899265256769713247470668180250019062166398643124622922189106667097740782230528265943415225174716677905279385221812020734639384305270863302092495376230629023892740084602281863162244736494753513940438796377714766587544131814539045943430747590633415168439513378608155170941492919461526639306179107323286422382065695430040459357425743729081771939352902455829059543471671381601304474851960249304078612324540094700231974041095705840003777939306013831017454630478391846774609478533465185882847551620471776336338894900102312024483009816778345419206888315830877679251916088662342850393511777329667681016461939418747682594149771703736066390796103631515521856808148138331744636370259776338439263408694362072738847287159586229042713985409922736774110209130165638882496584318190642447128657154726338206397847158669585997879329996435174553312952397088956763299430901514905770474923077599995174705355270390031659940694836834881868536496199376447210917560253595837580104678032129098234990477306086102042397640814871410209577171197879124559857999972423387975860882069157596942684789796500215567798357882947212580496806717080730041099914376513974097248264937276434895900079803317467019976822871552636899785470935972485881246985811501084337933748770349939347276543183983406702611082203754970878597998394565841479126868568904897276269436493489592004351183134925817497423639540350569549104487274747583961500498965532035420907798201055035675018433455882750211924816015737467358818640912431201517373995663525793264234401406134643634319034079920796719363121514153330622890049649853591823106377360298382208720106408845028268301243837922955267770859478365106119550945975375670288593510350993601540220453267739380279600646783654442992151759759354549474524165124612215298943990439246405292001725236703254216705255608942011963387213568894442042930687002873219982148709572627699085337280124448684319942389047763225044906284005589440079033565607879207072883266113245960191008815382827224063391104572334553239421812471654101850111823580260914525310785205892430413182849018645512879815134593901960696534915601151873511461931702348393729009418181889655468703576462609738182327596362844304824276011619405009268682093971175360796970989580761525936907612901030031092689330539642490122434115929684632878425190676643260179748019643359392515738730558625557601692488751610339163068260157685923381453900224530891827955794373386897824092361685320402957632269455576262686598816516844149593754808879387985947603683158092867277084022544811690032901234441321594782329139338529334998947047633789474303989893494221606246205438235331165101261827362986108762095397712692635454976006370188736163162241876054252139508457841927379010055516160265705607479745721697626009280204306759902759945155131832849263209322840178443321812600407343131775265274770851741714009101016244965569263804271628617992284338256787900211118986620371252172251439350258293604201085636239807231573305917340866898460380084107740156692967851013173887662306719005739515066494176992648621492917622317970660467662658189583887149549310634550314718694191363318200866235455476469591541226065775533527813693927669106011046652434957357134113844213838199448071293316898210764120769585166707911837043465090873386004150401890943057777209967759951708942506211123567742329891871418716262746266407519909092769526939823473158354705123917105859666495894758758520279456658871843329543530774983380108992037091160221563042746584605818057040187376566387343362)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [250274653576205597506572803,313127431740630872017408519,70456386216624323759461067773664432648,250275686881884169804550669,23041728506159402222755218484400654,309521760131547963826409999,111946928656,86177124881,2535602259293131199580342620690,115170382362,94768239131,3179184777706134175467579642396,2773248033166826051060619678237,20771653682736427095553918586753569,37783526090996810486309,2436495720376259463445487063590,461828554846790351815905832,37783526090985535410729,24177890131257704209623073411109420,37635916008439206875696,30992789678531565876414272769593905,30830520495764186554687255288386099,116242420276,479948568225676996370371126,309515561052550556100366906,4288379048182891887777912721979,138852469001444680599445800671694418525765157950019,70452816175774495827795735522111001158,297423793991242607867564616,479958604479581744309408330,70457359891139638563532955323616924237,250275687007998150288773710,110873776719,86177714768,4120019202840080170389483819601,2535607095438771179502602064470,115168023127,4612246824929923676,309522350517465511801360989,696982703006230821012279327862065770959454,25475914766627096899847914417197669,308312981777792938081489510,22717170333583424789525594194350695,3783299521304960605267365433961,2416735828444972180940004954730,295005647204108173386584683,114097164908,115168154221,3119720129029576518541408604783,4594210436187886195,696981374102783355927101626065835537732212,2436488466673677722497690833588,2535602259293131190784249074431,51428123608928045808268627471667452835650553664415081761248005,227305210955793596409877255,27585315141253940271372237661836041,276871759909884336914338571,250275096676392127540925199,116242879250,25475914766626949163759140548285203,30830530399284500837764638585557780,309522350535497500080345877,102316533950553316607260988708417247585655233123097,3763492480676610742045980365594,297422908529501671078990619,309522350517430323134305054,22068380834827200363113491885986591,3783299521305122776637540635428,3783299521305122741453168022309,102283252518,3773352469772257303688145933095,309521759464795296782258985,2436495720376259463445486867242,696982703574088768684406086027454928884532,30550780918099388044087,162182611182995848227488859443142824760,19797682029174297879332136699007804,23041728506161468258095874416710467,85080734083956028483959120700346536773,3367345621852282965716307153734,25962752021863695313052498836362055,1742383309149212469470205187619282899342152,2931643918988356115240303334217,301050571432061101766021962,2436488466673677724694029636430,253892933046530587658666959617190630223,102821303120,696979375635865440794415236090395400508242,3783299521305122770042350048093,2080014525801965732134944946546010033034078,301049685988345562901713771,3763492480381408725488492254100,766339856142994527087040600439864062041632470694007749,1127140161603398182880080221678863964345289,162182611182995848227326509919599760333,3109780340941191465814249509838,25962752021863695313034906650448847,3763492480381300654491941311441,2050237874164552062214156882898,14273604068550348956020416551939481689637524441,340657612754335202239983319254447383408903623530160644120415998966,16795717047988360270898171506070519,83767923371190274757764698398072163673370499532655447701820415]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 76327581823886890220617136782675067507538663582239323929000858839903968456200509090549721489352568861626191438380995156582314773899904895824303942394367335052529789677043497097947162671870736822307064891631260550066473872637211978315292025001609764838540102564750211034908558743912152373029250488325730806291746171163724848211200152399809338293909263643184203468676263372397491949184238646530819547367488951202147618005239607496337285189991574631772887599684208315254235775864988469646258242425871049313135139909114844393278751641453218082151493309214952928184876194740042810569614862237506870994880025757751583113772763379106013289009217352139552242087735201797258162295261123212121787695772881009077868520242025617436665357776490610902075045060965617996169836408740979863486032676314995082483363767486232100894853216597638343401964463800844875692873958654509541386298428603781705235938688598855439601021492218246270966067284152884393400555588887101167936877045153223235036097895179164139581017470249189740201683097543622685176510056069514965421423108785860980724968095928212059298570866633360203074140970508366104353471049768190907791910286212874021604857966094408272670813821892598634433234545583142509778554838982587293220404574167609699562139699269790810734975225163195205305510124047403190031644119843830619045200609068796400589267391428077040610671637487416848005764904068827925042269038487079697284242653763367860853702586908060704371030620509294260888005780281957826019189026787872973112033597866544873850492901791684018916545936325498812125380291920554661317131512472588932694415571874474107503301329971869040928087174735423042461162159625701630585404475392937609474690118356148028740057251784940522804124398214183074288251692327210604334658189280830884867763431458609228008010267398087305762658215209563248576796104404346171289009952064834446858934466037880194002684579450636282873712832092398663924684311039607892694740354535816482777635676341374104397918710529458941096076626484089871045192272228776278027480155664643575737087954217040060316539594959597467818945323483615635214342506717262842094603954380251213205837868459205152326015085178829639502476949537183804291099768995901239500079966765873958993299299938922984754688350125169799336491406673780129517051333141981096136089452492712694499849330773541658377131791208242535903646029247116582243698638018757418091845760193427367425852985467204747609621401870006658688249454031014462096134137561945885577499055454810031476008243835069225367476197389140439774172023918081365483094207874574291972560144134214964567144486509684332841641513242420185847397390548926265452706356192276982011425727363561470016254267186306466308192881283178641811701684640277696592195946314336643308204101580598255190648648579991901515512049253197152567257755459672724040073494828901264409051198949012904748694980049663638660634075153308298877474723753400574512041408570100413184123989965582990080869675602138780455378359375066286357953457243544034927981208609563994193587572153174306289191146563034967791159014049187434991014681893373374872719122804963941363398731347405055539717521387900920034484778550024127688907758274507096147258140171395051032330)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111947453505,86177649730,309521760167611944681116781,113021064423,86177518824,3763492480381408776077034001658,36749337333016075900228,3109852885197285618142229108037,93547345720580386363896038511431358689996054631819,766338758143400483070259980970070571915939070587344283,305885979580639835958941084,114094020000,309522350517430315079472545,305894981663805400258057634,113020540323,93547479525051577547634887725740994580165090514340,110873253285,86177191334,295005647186089369313842599,25962128096456822802569696576837032,3793203032468739777818263033257,6277847106710736757311569764542641941164882535534857983449,766340952269222523270225000249286460843590281228883419,23041411592298500866392150830880220,109799773661,2080014525801965717620751525415156205393375,2535602258997712979467032630752,461828554846790343225611745,421299188432699050684446247092559191340609322107258967963540035050,6277847106710736757311569764512914441831257060874241611244,28272909890472023149586910866244812569437415328978518727290262513777546748,5709578821958819400758734010558980428705338879]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 31380651999436473577003643023165959153760786823216293974346300202237559748774619428819872588232566063598049743458000717730285711012636702558400931175618095689742256281655544226038245912904847963714710471847727595890841025545680723574877701332525319510793392163305152298611883473133152570149245814685298296045386307949179575159552971487913308177822179679612152532783778358331796285338983053238354821727905357466777183979780509816211719679459961384877152815848506419829229324213012308263727385694325488480472289615448983675038169318616572721508586200940594263529917889994363700648553454347052240091681995182082801689727335854392087489400240407201374470218368957923550351728848080974329121910231475375212220991852580469699540068322268118823652000702701972658539214055434595365600558242489182781639565029519562907492027964884369248962759767656956849438619196444889322591675203004590178958177382803630690802481377732612499822900693415947994916601463879390354455115644865693398312824042487398226583248173440923953347086807795098376202339209910433841320461107538362842244700694949782341229084364937824114261941476137955287320874756854632072181582423406289165691203367080550987187315841005305171749981913708703213969352569360454504044081919880678852738161287164367012524749698658735206422760834699019953747755358933670881489935869879718715675269630507417287815084280518770072237670915150636005731914099246799719933974251258979809075991931949674004064528243135027966685261612805735331190176290411365869042825989622230385889249001514089411244461958052155724126582828314319880263592211018533638450064722261911892766868444443615182056067107703635246890324181756449510310782834953412483158761940822168038031323911643277159777356335428573986803017848765980430489364635440540494496796985260008954688486690737197687649226233303863289596599586084243494822932900782521124808816464969812133780432944469068191243501350358589758012299474796055277421243314056464449170009689149472769185671260406327281317650851405056914827258354911134900367708108232933915754037744368423383319986362924197432011828746484457804520568105495789540874191146451421624559905807042671258999976011565959069853372781984482798187678880396794996266678951561085602792132883314938788579757809481753517462040298396161244258101539203216944109173344053240581330463446911015891285088400017221430056507678514038579243053617656064564068154613469991975230860178016797932644626864324395131832796837402136542080828716253414181651437264571334860846739146205857861382031263666001354695085458165396438057572950895510972302453666447061496678337103231450475437338655278010972811963222189771389325105756536928682727426469222848700618191585479974458214318374683253791860985686994396872691864626643537042285707391569341787048895070291728329981807207232283607552911439605784684443020627542645489125092515393343115571603958920964427350061)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416716485041508486718147040802,696967412583903376551116235834102146799173,6032453256304777015249171479592212731305688902617535747979,253892933046519699504816912899402799019,6277847106710915174164187755329987423276034600005463349197,2436488466673677744486849550286,93547211687426816781037595323814934161972695832530,305885979562621037255628756,6277847106710915174164187755329986214350214985376288643042,2466199027616526871086307973091,421299187697056293738520789742904264394177642708662430623217915888,6277847106710915174164187755329989841127673829263812761590,2535607095586705494845100038135,757359293287983103430485560863756702128684888523118591]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 23002628735764690838563998329482605692656793225289634605384215083661073289001755564059957435427299289466399260769680301885349239051908001892480061461778735890044539380245194775874865377073158649288845747582591933102144142592998265549261955362147968660597069781196367241595409272736673039261992095737990520255518224932294036277139715137610128200370742362242817715474219932209855638489670580911212977962371500766896395547601013940483875935532856520100531916710277970856929985202072727503755290788236611369756242173223144027053493555697550861432017286720132025778634338299933292565710746943582385412441894967312151834036823431497118956561449696163675010649569286629314635246579152212268172420115931051628855961141324690078797570471984109261420646280578182602788624663154967111709993133406333012323327984308816055890761197506921412634108066761176650028569945349514185413259814595350326648905729247977471283020031546699527571960948067592446387377156686639429686862604796611996236326206975590808297926756399077149388920114093270796715314447834156480246575518199267267686959070266017176957801823287044537134157822002914866627184303425100350183849317955367623746812854655047691490774461994286862449704490623290305988881910200533601146357640144583459502810532430029534749250547313988606084582567068474802705358786310417038819357064257156394406347174431562353010669189663152893711850050110811172753421440422952262226820352753386728538787967505113288966156080725629243313215653656690353126810548099112365154543070020240893532182086716851574849494457665277658185590337937893778738569198379285834433878122665318551393016312850208159249221650055861914662165570054081927964251346498857082273453941973106049896225677563478926328611330234812908222920738435247873470545152531098117974782314010395831117651392552997105335097215042650887506331245963644246221676474337847411287711167784769030762002814927568396410149605080670352202384283997738924814921550298598871442972845888193099056056352656910959001973795865557171251351661955417130475794909251835812791905148466799009288217141654083403291529748979484973813186715477716010956931295647952487995266623332778885342273648842832708898990654227488027681157584466549727115081658287643880211318780782060461953259591783170891516305978594498963718250761179866897847934459118208446515390779738981193776539448344957004537904343504396970788593096014310326973667934329321495597362094492164966104681699557282368218493029651284150615541404976420322366075821254011715996504793637396185809688026023986903119659539045335362019509875674677243258431712746275902231305771815332499559029013820180278313255403670807614598629518370714396845079309018732442879853586541388025969601158919174835400993174299457059692539404420480544980597578533067509562134637127501590109566292704675095904989)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [388074338762350189234427927,3080149569840360739476367480885,2535607095586795566837647448118,388084079850297972158830647,85080896313544063617944993504364599352,3644777174263631538332431292473,309522350535497500080347194,696981373615926283982748220930853237168189,111949289534,2466271563903663596975080740927,696981374102783355927101626065837685217345,3783299521305122770042350180422,361484464525216039005657161,70456386216624325530816945786311743562,99063208013,3179184780067605682467221542990,30992789678531565876407676504610895,379620269776376397172643922,37192743583977506773078,37192743713720954689625,26043881735241000870702729293338720,85080896283817780883480220993607145569,304674690433802035743037538,5709671402691565407028321741493552573827749990,116241963111,19959772940113096557003625862895721,23909826915584906827883,297423793991242611088889964,295011108088938300936132719,33649779844097590302833,35420667275173707651187,20284846164662158320711406885869686,23909718829193849739384,696981373615926245292694270235690526578809,34684040540910610684027,33059484033738884520061,23041728536384761322409794609125507,32321614270791040505989,3783299521305050712447506159750,696981373615698460698393135481845781010568,3763492480381300700669818607753,2436488466673677744489534003338,37191554706249824999564,102822353038,3763492480676610709047746140303,32026394321216353147025,37486702611429177890963,470287197922664710911760533,3763492480381246595901639006358,459410703171527897864083608,25962752021863695313052498836494491,85080896402675740690495679971961870493,24015412928616427339378711030012062,162181069680248259861680166990502434976,26043881718313825678707287722989732,25962752094399687247816819125557414,421299188261089483122590088494769909088301788611455377190706649255,3451291181574673605939720165574383187456998450237010920460739406633129,3451291181574673605938256969058637795257091431365247689008745949337770,3451282952244057165222251513737838038662591497886765132001083088869547,51428123617904954418592107574736342893313849691510812724598956,421299188261080506579712018941664293011768199432571276197438068909,3451282949029788709949477636497823681770156456570512513221930322401454,3451282952243909985773336879362155912011163533946261638017737546438832,3451282953047354520898887048701984830698427152185609570673848015034545,51428123599955156684303290659088236699100640714851563214903474,421299188261089490795652101334628220613356114603363856128762878132,3763492480381408751883483224246,188758245818256041771140290495912908984,30108185147923100735673,32174472685761461819578,33945143970446965807291,34535655962384952006844,29517817271173190391997,31583672463447323908286,25385530408289024743615,30107896891158669957312,309522645737445879256586433,36750112020318482077890,31436639013189729228995,360275537912893099765471429,336094069753274360757033159,336094070185633119124134088,319167042423459685991585993,355439244482743809409620171,423138205676134613663029452,324003336069786156507732175,295005647186089374683273424,297422908529495076428683473,279289906697023172663089363,3763491271455481050856539723988,3109856503562975099229216086229,493256788495342665231177942,493257378863210619048630487,4278468280955347790035913349336,4090301392622498481251604568282,4209143638755366494641562392796,115168221405,4129915476241102157048018442463,113023031520,475112864947218479671548130,475123491568991181428037860,106578024677,106578548966,489630601404366731524511977,109798922474,109798988011,109799905516,421299188359172195278043557964207345539222434790003625455717882093,421299188359172195278043557964207345539222433609412004738306578670,421299188359172195278043557964207345539222431543376668482836797679,421299188359172195278043557964207345539230897418314880449617238256,421299188359172195278043557964207345539222421508239799389465712881,421299188359172195278043557964207345539222432723968289200248101106,421299188359172195278043557964207345539222433019116194379600926963,421299188359172195278043557964207345539240568824871797483014887668,421299188359172195278043557964207345539222421508239799389465581813,421299188359172195278043557964207345539222431838524573662189623542,421299188359172195278043557964207345539222423574383228640310499575,3451282951038583864912830997940617707663272519950049266456775994808569,3451282951038338647667360336201145313252049246060623339423692707764474,3451291181574526423500571664758111818870083743043972369421890516588795,3451282951038338623717732826842786574657310172501525683972319916595452,3451282951038485785198215581053682773453534900161707371342597538617597,3451282952243934517678996829927491678233750901525099798180676364048638,3451282951038338623717732826842786574657468643333664048023061127928063,3451282951038338623717732826842786574657310182172932240889353314507008,30255578934535570725121,34682797512225863112962,4863953572553267461,37783417951811477477639,32470161148247404026121,423138205676125801732086026,3451282950234428206953142483179681625103402014573782691389378491488523,35420883269812655397133,3451282942601178239618333204069292922266738478548045158573130174601489,24795342688717003561238,421299188261080506579712018941664293011781500863213994091240921370,3451282946618621435967831231787602036697966117125311762927372385294620,28272963879485187057687174346859102207830181303210594533502494240783898909,34240472021809630517535,308312981777792936201656608,3763492480381300689674971224353,1897362867705671565399759730195088931303147402766812718641590016039832413413054754,231611678186757110315685620060259104042452099683865771559465762000113048131876,3644748160043960782833118091557,302267467019820483630143783,32174472685761461917992,99064256809,35569592490168375712043,94230649132,1049896470536797712518548265266,3451282942601178239618333204058403886525268447717217171135313054964022,2436525944407211570107343935799,295012731564508993519982904,2436488466673677744489534298425,696981374102476294813105850433238800832828,421299188261113437499979768178942987989340170900640918583479540030,411048357058066173695498560,696981374102783355927101626065837685741889,3763492480676610673863373527362,3451282949029788709950573762725821858958809220195049725486672271808837,3763492480381300674281539541320,279289906678997778231400778,3451282949029788718928943696258891211213596068779355385987979866446155,392916535835196397548017996,3921925832277013384419533461838,36306615475246240864592,27585225980556892053241344731945297,37783490024808610928979,4090308651047897095818109196628,3109852882245806566348700850517,3109858921414632362678089488728,309522645611320897482627419,3451282950837741117332104971376004147003037435913421676134296259041629,2535609513438380746312258525535,3793195785555478722275456653664,309522645467177110828194146,25962752096817538851017280992876900,230931840426270136929818982,28189921929233952086376,2357267556533577324573147830633,914746799889189085788320324952080806713706,2812770241374834219821772183918,3109856503562993133419739552111,2228552017806835285577062619504,379625582438669625524033905,35420775183421598570867,35420883505112438839671,290167581445112009000786296,290167582453918325531744633,168822178809387606603971444087015479675,3763492480381156550297638574460,7356864646146765486852375785961847528991180199388343572864,30992789678531565876414268742539649,290175255524937218701302146,29856974740725743986936139279145347,304684728399169200084916615,2931723701008756825879322171784,34481304692310739782954165007096202,301058541308287839143500172,28883300220580402643788181124979085,307098446706524521676904847,28272909954657348149324131011899174346940041148778118996461872510757935510,34093618750726335109528,25385746407323602491802,3892234614885201898028365322652,3451282953047575101481183488474644211233830019682577357436003430603167,3793161928547610526922280999329,461828407020607583086942626,25962752060549764298607203038566819,28272909951364129102459215076751102478343058004802199514756277902615943591,3451282953047182782622721820926904474395008289922434098613201461483944,388084079850297963568535977,3773395991840137655824617052586,85080734004727866412416634278225385899,696981372966780223431342817348940668377517,309521760167550372834744751,3423140386208717233,304682366206947704148236723,309521759915285021760068021,25962742176372263129399068762053047,3451282950235041279999834260921900957608674702997823688535501706271160,421299188530856596839076008765246725287330186261320782144628234682,309521759573011450078992827,3451282950837446812337379358277390880934019261181471567286308145371580,304676020545159103629892030,74445774203715787254945616538280204735,5709671416650001251754816520731342320740637121,421299187844175865661646125591154706873700810559190901292027255234,28272909954657347854992197888106797976268937722216536163600800312179202501,3763492480676610709049088317894,3763492480381408725489834432967,28272963879485589012889565215845669213334417691265051790567761834905868744,3451282950837446875195103367461510167892678039147219253967487159409097,28272909954657347879610902130209242654223926663398508574812297706139982282,2822654423304230979103673424331,309521760167585557207357900,3451282953649784549219843174255140259022944265868260221281748774721999,2357317124706043034587751717328,85080895838114635599865756829499791826,33059303711606328695252,577178715886279451109385750502753301633494,301049538378364176206338519,3109856504005751019983640271320,631635859755516942799583184777927449516507,696941492232277942986023552320022304397789,36749337333015270103518,696981374102783336583550101968689448753631,32617194543530491058656,3763492480381156539303864474081,308303093296051953671117282,2416735833167915194939288623587,305895130138592277502958052,309521760131583148199025127,24015403015424706445376282373134824,231611678321573300907066823308851465842120265690541141714041270240769565694442,309521760131563356989200876,36306507388855183972846,25962742157029450015565003040397807,23041778062448813709110373809428976,23041728506159402168703226862934514,13203380631230153812631440553786947424513825267,2535592584787124941598610725365,231611678186750526288783779911621799700288126027949152040469187583790474500599,70713611106302694282230500433349293098516621811452976461945343]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 133669062076771857652553813665805633583968918592588354470471441714781043641158720362879880302000871475205391038734271687029785900472645540442624402549780553378580682726959785254703916161856175895174943561193154968202684106617360939621030639660911496382883359984439005469793229800429932330269119170622554897136787063865459683620348213238382019819315249004985861987729166842241870430935935299766885625563700080145288554820387570423664344763590986276146864297698662251787079587215663309343407433780942726138942855957177837017734782726900686588014587077751586575692493955652415359441449875943902700150586215138408454580431199351710224347686373620348368269030188754817159531819260805126907846075775888613692951705269196967574448610461788389419158416832834048322768532988374432597975260980251506630234439921131003019152582545763439570708418686877764176401315410825957672662541891926027674975692149417620669778349635471382283448004429375173608762717551798742154333103095070199598240467287753540469457007802295746959358257920131754974539602949066433231444474615724577393517848342130638063972838510423692319393864338109358467118406115309195849198745814887476563159403647578866211644788521263653784666890229129172840850490527661330060124448653209106301895055453571101435600298172301930530406711864588443799687514234043753264472347383949774389432906595894523293293029150488472943431679253265683722596522471881046674430242283193967535075230207175406598369646156153187159363245209076537158297661943560892511807468417065313376443887850276226692994071086157968315989790652043728372021702570888361987505856360552668676449447906131816417499835476492095621856229632271962215319780793770946135373829375486043154282278600156788111576375469522204698545824684111172779490596010565465304826001840122864006846383196765070328505444760895195956870991655098941648841412423402754302365784946856666635029628595246233056640269683890605479397029216391541069561088656671846127666063124871955518993615346268547732573883297738387055716585194627909873616705035255388852995823420189380637667365089039258716230565369084352102026924539498979517272200663861093453117149663326957258012334310967398393252462828025732750749610715503881290236184092236653489621197856924764034795628441859018901830610551774222312482391232701989922013687042440449725981909347224147992046939562292295585111789220680901813321295378947170434291030412718513552331429291994133286996336085794429259578948405483031781777124847149004094067238993463956648033471861473352020999200065177856008069634105456536718403573162333199781369810108767732291850947830097340170386494497075184427552124094792498317206705924398658367199096566586814012693227843331178072908952751827853279608149005360776460310730667554074370753411395466667919306607273764740919737644829151216946971364036319939672050150774296940908358773991002258014612092637814212471003111338959574713132372320882084976414715718055691024904640849952551798328093183899568525079825442100434218698794241268843625933033997892668067530420332087955568543166702222886850591746420219375061503432824829209423221802596085684463164066107154532273521300066367469205137617561841256495803684610827814405056833432766608121184408586090842022928047081063176849358446900489874856436903276516313625814292123347288936099289789311939692476315862463431400221055017832376482786775383693557283007368498345407277843735208698361027686407073899122999448654377487733868824326913958701935216989829695878043673724073693572270637819661092680383286137203886583122547058449449477717123902657039340733434089912855253046700273554790526134448433240138127047249982915586879268470643348582415371019661146804716454477516693103222361986793018568983913831919304897718152363963661058960424667830104034660921092333366407803477165023686398585331056128308704158606941227302487174899995820273466045475104379233765941840854727653079559739407179674164991288069151186700177595051130420820491277958671229172181108765941234091192491910560340722360218815260)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [579285906007988436431581652728403278976458865303760303301979675137,3451282953449383172331892620019890086904137423847374727484129818876420,3451282953046373613003792378567842467586077157805031458964101470788105,421299188604293653931126993891046760053792859067007630458460477962,244588336937372382973137612716209871371,3451292827079328866165266903163221215635103296208394651631857223768588,28272977366043552165387975660085584603172751919648976640665915653144615439,25962742176372263129407868882033169,388084079850313365321619987,3451282950837643046596955614250136742236739428334512949596526052547092,28272909954657347756912483272689911041334728113346139275139888969461701142,421299188604392429519375222280451492471019660186185375835650693656,2228552017807249618943145875993,37487819466748268157467,212694653870081251430629978591428778524,37488107906035924113951,421299188334640289618092992628441123080653811445420481483008547362,309522350373304133230172707,301056917976823518943517222,26714002272539253152296,4486124022847380010,85080490189924980418096507144166087211,170161387176995477069626962895728024111,295005647204103770776640051,36749301299813494135349,257528356446190115056556602,33797732162838648166975,357850307612056555664677441,3367337155682124784364033808963,25962752021863400147132925269547588,24015373314535170207209913720805958,301053670575148475854985802,25962128094038823589387852846209611,1897362868810288036171967061973157854040471468071896306240860803054590526026062413,3169263123504034417097611057743,2535602259293131190783443769936,33060384707474399074898,30831481242412103922122629107849811,13630789516704225927292148277975637,3644650234838800546445638769239,3763492480380742148762907875928,243021246520722781740603994,4090301392622498481252409875041,28189921856644709292642,253908023169185270478725872963636599396,10142324010852117916111627854060137,24339961188000683932649102191532650,33797822254624552360556,276871759909884328860097133,2931567749578026543114636860015,37634654943364911503984,362693684952237913229597298,227305210955804590183979646,37191897052389272590979,44580974239657982955517181155106943727341463542413,35422018535405181606543,421299188310153285673124561475648863258160296931387464376399075986,3451282950837765646248263322780977994039858679212510289567675747048088,680645826161727554313344410589044968659609,3927605124642085530,421299188334688189238308701826026051025242028961218867222031538844,51652612997558112590493,35421856282648058960542,37783417916627104864927,37783417958408547637920,459410703171512495842433697,51428123516134749226275161150549997542993966478163861616630434,459410555597559907776633507,421299188310117367808885517206195865875722992481108201676689283748,279289021235282238562310821,421299188530796725693573512809797837785367514922206635271127997098,2951402603913293970901254085291,2436495720228649453464509323948,4209143639198070324804252408493,3525793483957514632296224037550,3367348035571725408464978877103,1267792054142494204109090364082,10304553583165017636569135665093300,8600633083084024112648552952437429,23041778053986333224013949181926070,20608176124192823071773857920719543,9087618921352024811390322480585400,28272909931617270945645470799762879980047567557757774771711630415397558969,85080896363065285472934564519535352506,85080734143368688331677951454622816955,85080734083947566003203784101304638140,83085512698250258351621328679371315901,70456386216586847059251190246918003390,696981374102783355927101626057038639700671,14274186705065594804948363146619334659224279745,128617809089700860333219428829049656055407378111174,60664682252001687756168255950697324383790985523155014730848976,2436534410725430145565474986705,2535607095586705494857716996818,28272909920091306097669996713449120541134938151797486172188187551798827752,85075865770822369042751486915555171120,231611678065387979552112613076575195472985388950918342022565949480662217792400,1881890118967272017599482239906,76006560420846149990892802952962258230037730565032,85080896283814154106021377108231068586,1897362866711874011355654629643975674100870248511181754197587618901908793003351037,6913927994247823923308772547804936629548129279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 48457739244755984613970497037807008763674062182755145939380702414532117500448860541049377794815888019362731694627763357879257133231155680608344628508686888158502398873069658213994509694127676724322250108159373429842089384119118492670811687480345718845740183693730828469782986766924184122367603210481632467680027967504775269047339954673886082518759020995399282068095205933145334138667223883316512164671842935899442498102500822754360411376240589868859718103784684387621675891536566547119284423839479810048579429007333207667771721787517133061091756010217487057697248026109959406431857030162675919840327187062149191856990843815183061312559383743073675324100942170300438697821785152415393482760117684605577737392202505677878617978111855015840441469129194313435510685225018572507247251529869630209203328615150501128531520478541537886461089924129685839493879081282566816814808633324199549232972843407668897854137446865191080563083319417205647933953321673188136700805763561000554775626401109587780449212624060641881041172737700943906337437894118585587607082074661399024464638157916360412501853896984323386810731492260616166556089638398707840586010296814931030209985969509715298610249170657796475789295701426032687808406767359287076927516133785490128530531243204260151615135337256374021529209976825831373274148749238549367687146280971484348106624809892139469585068239994111529189512411935697071376464747986360030934773780771098915586876948285011215981397424681939355365821128736364542246106424149376259274329223027885772653671035092035881336564335430738812139916286002092031196309704475016230397101525439947006614850582027592354823748809706047962555189920618597917705415895677546932997178102770841697693010044983701714971753594258809907665149467785572314185624211708895925867764422130125036710798241911503104464309916925914868990702901358423638756235424696836994812236270913478974282321340853845524212119328588231160082127266608644043945973069302179927174493562046741047307120112385001139231448047634795051685302151957052537833056146609607132848055353424410232967245365313066791864319441346596750811218168199269816984954049961944984607210584675451625426316982345655794160231104597782545294102550469200284450908935353795278134578269573844794049435843710282304580910300177464418300113728765400033267465900108335990876806128379272135638511810465692157612585538390303610803010650210124432058251517050380181598027235880147782783528764274437182717544545566447659313408927264760162571816568946966709213511809183978350270575303787831985522643380302370564201351530649323006149473398814594668760130295104619359034639514029442483050516351902254338826653389498713487574544250151532829525879760004766738552461520287434034369096704693473940913871779186644208855649778036677683514996447681927710063349511859127745181908451056763777967522557936417664189349093000695307872417685884924476398491002795240163700699336888378651798541687212203227065884362409942274431545867099420914830578035598356390306363241077835559621268640159548228431888494850058858912662640778662792377245944667331025814039012175626897816355642788648098332373585330393728210846884322037789921320405978273791490702554586587548819019627104477756689386794606210020196085717388329333146707753866120980126857586632)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696982703574187846202461666431055875578939,691534862065506381993547226121776928300093,37488323869906533653567,37488324114002409987138,37191734672094975073348,2080014525801965732132583763304575209905221,461847149182795861154798664,696982698705854903083654755735878830333001,3070244840157428127491186433098,35420847467519326854220,307104350925728376260303950,29517817271176411782223,307092543171918399801236561,37340497948865331534930,3451282949229895757888690429543299076977815914337260019877641555024979,10385851542738602978499239236574318,3451289536070140663967221030565100748349076577202416762869702347103343,309521759915322405422931056,430393531643407235837729906,305894244640800547561446516,34536502762275232357493,28272909951361517607520794056874529860444694325507377732475162033633795194,1065605694123323202886403400936096342299163153603370110,374785747035486605189782656,461828554846755158048349314,2535607095586795531661597351043,421299188334649269084152753695970566500458982168484357158665624708,3451282946819488691500205016230353944867467253259669497038749622508678,3783299521305050719057461845130,960849276335010646989219394831348487276977704111643792,37783489987422799666323,3783298310312817347042902776981,24421288964529243791253746905586845,23041778062448813961316353404705950,3763488851832612035582506212512,3763492480381246611295070231713,379621450331966117467987106,2436525943521749829174854392995,276871169560024181851692196,309522645737445878182714534,305885979580635433348996263,301050276284162520556805288,25962752096817538851017276697386153,270826097595949486737202347,309522645737434879845342380,163513705120849009428325977458597371053,32322569069099636366510,3179155757435102593695609920688,307100808070002313457343666,23319422911065019686070,35420883496316345818296,307100806844889060970699961,20203696714369596246749858442812604,696967412583903371714232239643079863737536,309522645665377289028508871,2535609513290770771524779252936,2971186667866800910915966475467,3451282953449383172331892620025335934976552634547313700946067984391374,28272909915159613288879012865563894730628312993515906609357239486656715988,84416120086088964778120943507185507549,85080734143406172115689785660422921441,28272963879485187131246963596800451403562404564716302022862994616653618403,28272909954654937472508595780556885440967641161045889898830559318710852891,28272990846016885152118827591491509299633286573425771078365594110003158390,3496097430124663032834954894748,10385851605610567035968202602880414,3793203037191682791815397776799,5442013456989499872499655902723015591716494752,1053714924651991962367140609291533174364189976364359075,51428123561032079525080498797767324353424026465998537371852197,2535609513438434796092506742183,25151445730569651220407800007073192,2436547711122496689609221283241,3451289536069748345108759363011915164168006375222748505353312709549489,309522350085040771729628595,3451289536472071442220638424537317552702850859168365301463216334740917,213351478877943934578174558548930469308,275666523384999464892767678,276871759909884336914472386,301050276284162521898819011,421299187329245390578409814941889003823546853562753458371350076868,2535607095586705494845100039623,3179104981370069146353374010824,28272990841080372240272998465347508033647459965481839536790801712063356367,15543241090886109706248984805088140239569012438860341847754286266248524999652843363798,28272963879485789487763382865544236746153017308816069323540711368873582039,308308994164166416058916315,94229994972,3451289536069748428918570844971858685764563790602298765594728386108897,1267804150484348167693430791662,9991730312029899019302615924243957569439505917,85077488393300012750548899920951483903]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 40877662596008542939817927298179125159002263821448294388619520766105430626216522430972721439948035105219677706277342321989566486832223789017988618432856397283822668556768468386755624852299248892959420693613389363621064998288762510217957421568503702975827255449816501899069249528683106415372974533169312866926162346470657255719397551805827931361989730624057497417085475675717071017374702776570476555689923263424664306201342396598609231208889966509172090347435027057199985931511603951929412857393256617544381049933728479044148348187895181017960479322664595094927980989019704261024467912388771977948617902397088526133055520342984870627216768653916396772075081757926878465304130335878664159744619162078402514222634011693134765535047757667036453054023935591534152265171203330373460389783237155146958007593709455491968212528683866298701550055447576844170087590631790179573655137985682026299200959703224098502686925278705857995486727212498124251413857890014509701193102264113422022886149942692375843525226744061725802107924683367467466720789500246633304542330939343146624538547986757959537847150083176689276778801032551667431871560435682509999806701772881349377999157922575128255402859974529697361941342510399818373471281629800281465045985431469861525021285333307093749048476147365667423059528867921115980922846123990823121798557134371129877056671108393350055158330339503162613883029800725858417594267876925397262453592934325586056425032551737626654899397117025267274361602951394150684960385233296498646918674151044333968832316801220981618672130760514307421706012248753714945385510953937957641366440707981367849446147750915243797126239498231450869909033725681301213159990954516059209837080809616452783361573752109587556363861064548197295544955756554078719560481279619085227056169773715553360083302385786846962984983560821359400660293854191608798311719871048296064689161489872715563875676271648539974411757136922498623755558736293269946710768224907458475800014133491039205008937071536778690557649517508499151798136725051496785043628204995370161105761895369171907272931378801983080372555189247254670184253230757975776503948454703460850735733516742907170547420502220137833661758833436835259646916859655278348068526140039940654259110749763095155497298072101737292688635722148246768078724585805376709864185243385922146698429315449755604912366650096649791536885493671385260059985259617447169697999234285723450479543679000554643992727882510684601466142517776796782542366356320740271009974985664400103059879275308798532687002431461901324918633230449643946924629713841414321323670453385811924585210541816979476051786645842728078746191219682999289027887469521253420709311725327336405154034543600905701284633754787146035499335484022466542382257037052410924873857650675615362147843909765982505858382199394313636287290114346508065337664875646394281199194899771502298519100958318173211207467082205243155350611821520679872399528919175128163362494369017715572407138605939754822791990474949743638878157804472682481109046169881905873507496713158787078602685361540093506436289994747858481982341213943675841856781546511523437877502830709172797048369335582213865540043471406739099432)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1393966071762472687780312526587237726494232,3451282952444777274239554113245652876076149559423645189135874128780969,3763492480380958365525756190388,309522350535468915193945781,51428123599943099117378458092022100590276499957313657361047233,2535602259293131190792571592387,421299188604392429519375222280451492471019660186185375835650694853,421299188530832643557812557079250835167804819372485897970837790408,309522350283243142510419770,421299188334649269084241967567794516004135122410851990243545882432,231611678348552994432472455337999134261517347500740977983686659952142134976322,28272909954657347855090973476355020920490374228993561636912471751202348867,309521759915375181712629576,3070244840157428127488770416457,307093872184388361979371339,104453505264342424194126595120385474845689057811363984397364669872964206021219120695555530546693218133,301050571432061099081244502,2337461726749400340256096919384,301049538324314381729177433,29856974723800339592247008747102043,29856974723799454220641849069543261,691528879971449522330355999681588249730911,1897362863067482330909131857035191662588730342588379095775993153542964111430786914,139579116047406914187329197901857014482057622167399,3644777174263631538324915101544,3109815400085126236027799641962,3451292827882920598686240973286017040224731249226232184027327878831981,3119687488328099291270843735918,28272990841080372240272997734507475497701360425995715413529037131094073199,24015403058946036005546125238116209,1897362863067482330909131857035191663703909174603491414033365293179598544102956916,34683914569881133916021,1812555803146926324958976581527,3783299521305122741461758975899,1897368297558592131812213321702056324974453303319186745843985644000173602575916967,17039772999334722879350224727990971728993460136,3451289536069748407966483372196035115172874426241512186261664191913898,295010370147117773816504237,4209143639198070324807473799086,421299992196062092769436160956989123440194712276031090127291719599,270822702007711306288635824,28272990839433260475281106787222240847186289688897338821716555734423871409,25962128094038823589385652212342706,3109849250008075445639591141299,2080014525801965701904715870424972638724022,305892768721132859352686520,3451286245060829936956251398260167733989033707528275961672188914737083,2436495720228649482054496198588,284124281611710407660216254,309522350283265126031859648,1897362863067482330909131857035190202023827766498656607306278730675134536792285121,5298050819282429965042646874414295321305876277255678251828299075559362,5244130925948128685453312844240256059958601988410597106866091855060931,5500250419286059763502649487566942554684777071155916055411228316442564,5338490739283155924734647397044824770642954204620672620524606654947269,5459810499285333803810648964936413108674321354522105196689572901068742,5244130925948128685453312844240256063285224199141780616840744019075015,5298050819282429965042646874414295324632498487986861761802951239573448,5351970712616731244631980904588334582653150566100759396790506296057801,43732916136207613335426231476591204523101815382797146213227677639699767242,5298050819282429965042646874414295326174120092323599684822746398629835,1897362863067482330909131857035191663703871061648275787693228938946955205333360588,231611677620542276722306134891991437609022316909584008805128253474395256692685,1434200657205814451027553148566354068015794540495903575776128083477259024182809827572780834766,1897362863067482330909131857035191664239154287274654395878233128054820596829331407,11882470973575088862967404249691169530138395491903675596730158168214707085414327610952622312398800,2773165830933891100104580145105,127329866336246294567383926151842635560788065635161319711534828019408624766781018870063058,1043086265026529645096009123035895071724558266101698886582920128323887765916051387063384350707,295009779797226828402892789,766340221518616228578735667886191775487609270161907707,165508845783010271029999256279255359485,11107110622448441762810362592906628391737499646,127329866336246294567383926151842635554805043842670166165362212556848185492587952791035903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7758512973184834739617608816563129635910658515418827747454574774729628290830040241834805286439170133293860343293589756911818616913200124968265813254227319909351690068306301784674312628544981139468622308133805692067131790709538895905652538532227922366206515790027004192274929728819613874699213834745114715227997831786698763154299110088247268741476568372259867775445340217050799466526095990436479545598105013172911633587612984068316876964005572622876133318420879488664795696275385510930767316898496510738199701359030735873544007550427856284864525245706445208500634227054055410268787533965061022605642447259137266251066274458173630046881692971975523684283276897942367589384837032491356856175718207115820640576279914204769249398836913078235000864874573409102203048176753624085444446950311356405789131345785120938683122524200832890529668482034901241526877639140208596369430960741795252519613623018303021548957301610970646113748078111572776665141988045308595679923819703541061998896784125898812527656795552506427057028527018014094285926262809167631693866928749104926085222142290988202788255031149742173787741955328666004206303635370839326293565999513807180876898071172331580725995573706571261752633162770639995026826704447275009086254797325823445793655044574802877863477438517068609133164769134624023903153889762091225836650944971352523039200818046757399132438306745896720167788997534622106373921475040500013481625576882836144267852230091770899211110472503051503359003696910384403762832211366586445980280916215656539302704940456232779118101518016887051119457608119658074006441006392244008916680384330052908333751322413862972047505442906783829055347631118958092913773946256160066060255059407612480926751365411706660573187931389321868737330689716148745192428258382309846526452535978717970794204353606152090966993855225066159285967130475471812009711869528861326826394178947495497680349136569712658230469768996517687968748975666583641716637658360990378645315693170602174788289351864112822615143920138763330530424786586571183948023694718635550072699733221439654148462766177641617664544760006132416059067859669505797725813666967990462969403303728686404529180652184169102276112966818179971179083934035799938512358244512832807818836481035540887462351519299028371949886448795833893532443089629075510227902842630573805856057015021142617120551453341098319151437719000565071093311515192332552719533981137595478645808461325983578167971901107088229894081790366170497328909160729242596168310286216264702827537540374514305556388414349570742916267980860316945351969974480428162449340143379684128821434036029699481089915957176258915862110860455818623949665423556848097272409447782742809637819588841336454176157809175834457788758277590557644275001619522201728143436529398640347101743911075226472587926664629471281475082716219970307614045649225757905039226422257250055098937222459458037196610648496817746688542351679451736136387097108256948210550143227739260423593179249265516594304807365296152476925518303268462589187105766737816146838800681555313937440804094872623915465553373223417791389763898555936500016885767173097581349228315222061357661413787905964217625272721780376456)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15543196574248815254807608172832352972997948932821206481070062120536836525387065532416,56377825827973983313983,290168910709783553533026490,231611678186707739152506932250323827924102755614830124693749317031498007191739,218841106670827722264289469,3367337155829698736953710190783,15543196574248815254807608172832278134979197025041381904383104657639870078687729885412,227304768017763045266858231,28558900526089675608296524681814265,25962752096824622490822376517247227,104449767071071916719639607851602330248041408127197037925031759439502989815080629244554323099786617084,85080895838113426231216180445368459517,10304583293723303614053386203898112,15543196574248815254807608172832352973729636404568384783565949736046750011576371323138,85080896283817785163665322033730822403,2466273990020326920764349260036,19960198792695831695346800077250821,664292329748109851069134687919590429303046,2466271563903627561578576093447,2466271563903627561579649999112,51428221703619034056722398988172206771956928646907904415146249,5709682289068607466861098061079554309782970639,31732093114755835896080,411052931922660649335398673,950852806093569372071737762070,309522645737393088470425879,6239019592997984034583568518174230539881455445254289134240213339083097908896249677228988683135302866967929125,3451292827882920487938031312048316777640172797698473033498950066151719,513810151120622790387409192,27156904261108635738410,134469257745065513670484296838644696275390972829997,309522350427382523064328495,296219591114641966700994865,28272909944773874408442242631143243776962525218175701696000953793001562421,31436566948994058133817,696981374102753636903678039636835883295035,3451292827078961166011047338065605281857380460336366543789408815849789,290176585582277488735953214,1065608983126449843043044246157962888101693704470962499,309521760167576760308506948,696981374102753636903678039636835883819334,3179184781838457049551477842247,3451282953448917383483591578274271024696861344447830935770313649987916,7847143509089494161690586295680437671802905730046942421330,3763492480381408787072150282585,653316737379972075760739856517130686359027168713777850824968511835,167502930630754756902391708598337937763,696967412583883564673603673563082477543806,3451292827079230918150948620295256627450434432365467314851920168788356,421300393930525267031352987421353286891011447473227445063836934537,2248670961509874850176664857702510758207890,3525793483219698919139366248853,36749301304219057398166,252571818856393613757007678943158772144,1897362863067509294147410797724624099563904225083661591488033582829685253061124529,127329866336246294567383926151842660122626740441484025527577288037512907758460459550974400,275661800676214423111213505,51026462672627093733800971794363799715554610204676380246843861,51026388915271321261155966107576234672860689670145970284536289,301050276284162521898295778,28272909944782712665771369099997582537806698836421819703990667903887122934,1882544195817290979442669548130849845617490795640471919615740881216515391846523391]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4442799235279260231903086636021592414628750548008120523751813059394721379202879502620936099355278069997961454226061085749245425665502959869063909162979332832710585684373781181908204769667529719478698914087139331935633924437679605484234547407890604935824153547230433063406109786779056914999717717890217275435307295593749673098261545274654939852213659658086685584490553889326210477981363226301540510668122428435557198202774685762330311709917278806345906128645440695647458886207078472185057514274456845022918309764599572718623020302671112087711561946904287593193982467690266594613963079243967369013608333986060310955099968558628008062867326685687378377802996855679894540926330420625793602855827042846155852626648966063278653389876422608063417647226767768465588226644554049409468656639925500037049200924613803428906955728457679649564345355266203604307791034129514717758843016201555133314405954379162720736837252794856129479203127661242406307609850842982482055134804141696986613289727490331225114118389417930116732134343546207668657875117531476783761829807565026192473150829808701809547936412394879057429399950141452683349709735786533344836602701218725144918262169784973280006062827227507464172534932543758357555449142645459465462634557127676339053461429899663679562578510554133187478894684559793402208539568065852969990233607721639448791375552920195499947817118080963015271993376800668255833916753708562645694586546085676879322161238440149619390099008903851148559593550352903853595595162244607041448811352668556846190592834213995414371620981421520394318417817835029258106748251941615222236232144806155416656486459148730172681397376000691229148349241733896037638646332084848772383453184971484701108817687444459630767886902922711852372225417430083024987731716218998078324033030383287924921277051058314748879593593315253778928192344251880394868388372003978425109674284639986835484756277223326835299549448975012288542534938510845553978666242754920850815176225685459295383948870268457989434305900679281851615521245673950650413621662909655439804749095902723272453702438977710137063789590892674009138419925491710070420068080597613684368917023443087846517726591826144061309205908151678011196578271772795309617570772912664562612032311122241291206456539738504941145528023918939639949690750778092328299574757279026053661912892403183762217650483484596456904802171265194492973973864419830088308391249533326530335090845711694069771564439833745120995889065924891213740280578068742615727733640480942583116364825527884962319117938712442989374768994239128675368588403948081848185683220353163480816474962997369930208100358875670443129276552551276110101402960608039613268708959640327821210088843259819785528140572981971032907716500522166579311864089796092000913667075687713545013218679572667114398269489537923185765199250134471899988502147860503883720081397519666326478528212468447318823873888341853331301267992437252754388698318418870365024299242754583272739007651010470339639464830194179302914351126590688290673249825275821398896213317511031444810870975079987019747192088565471447692786543405828116)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [297422908529473087269970451,31436548934595548848662,30992789678531565876379096182628934,745385576194847825272360970181831409308952672137323079,37486918606071883735636,4107749086650344022,309521760167611957566513802,24015472387221949565587707439227540,252573928226992393678359785033706676890,51428123599955156684303290659169386174782268079954452854776505,36306507388855989281513,12489773150332339155180026493676806509227680500,51428123584977322351110012209616536270363906192399042331190007,257528356446190115055903481,297423793973223808626893562,72450228210301701258760147431847207677,297422760919513692418056958,2228552017807249618943146271487,766338757474389017479554161324900661538826940842943232,3451282952443771846406671025239606683769437566005272153253444208993025,307100217017585012958995202,253892933046530587659297560333320659715,51428221703607707419033084490556128214503377453505570937938693,51428221703620860933769062616819961377997824000682474330825478,51428221703616476428857069908065350323499675151623506533196551,51428221703618668681313066262442655850748749576152990432011016,305885979562621037255631625,309522350517430324744299274,309522645665370691153437451,305885979580635435764917004,27747164064665387049741,26714002272551601185550,34831578539479455081231,259946208121448173377921808,1257880076069948437562737533713,3169280050826692272139925955346,10385802025136883935279261779665683,10385831759876785952599403114963732,10142413171556249846133802480870165,20203696703488673520364641367892758,1897362863067482330909131857035190202023827761845871814499890705278304452964819735,84416120105873029470470410794578518808,85080895838114635157125884663571358489,257528946796050270118880026,253908023169185266345754480522927448859,83086648671663730686843616574586757916,83086648671663730686843616574586233629,16414704314583192586710905811185851363873006366,128627310138182612593645093906624390137673543361311,57422600641820077829835391006102070322428117816122430572220696811689343005739599910810265873468127255656420647712,6277847119135150962439366535533232018931940674320053740321,1257898212762012445133373874981,51428221703615014927219739005147146618113891769581847542932263,85079029856433517054833878403169952552,28272990846016885348278256822325277723653552503816234544666238046832599850,231612340956632332094504730345286154352908024945490753893376582631190889931564,1556478519206381204636791275745413822616473701399998168318927945976706507548580285097837798190,2466237717670549623838492697394,3451282953047575200256771736697588432670336796708050669107442453750583,309522645665370678268044092,3763488853160777663870545044285,37488107697127642145626,104449767071071916719639607851602330248041408127113228113505230675350012581415217979996139897212838750,28883300218163141336404689796866911,309521760131563357258621825,301058835699517911549027202,309522645611318701143827332,2476177510334555939558418129797,309522645665335493895431046,6277865080988801888273727283347889286298736077570921374625,51428123453277025217091041863916015782263900799055493671592866,15543196574248815254807608172832311066996661612291544589664739906221157593335164248998,421299187329245390578409814950530365227815476705194376901344273321,10385831787687245000189298854503338,309522350427358332196889516,3060848114398362219712550581884530772528952220288383299792231667930349143847019439,3109852884902137712962876285872,12489773159641803389255433968623826074333815730,855652491846221141767287667520326289391955213569996648519943517116359823396420654965503219682647564559316,315254232103632378127129172435464126137476790379346213444045779359397025244643265190543549813283334698304509799769063,127330048883912433061109982259412446598176456718424411835683578794585497822367903071904764,1524632503733984713405560958212468447126525,421299791328806568068713731051585892319923721516825820319479407615]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 17873005077157726964057243732102330414970349047303435604653961313263656532605324975201727382797472869444191463047577876263598098143014617497282980670223115439087820080572018355706241225627784626918176170252273002719909771698066741229205484780317604086697105118911393009075145115511265644072688009372842511901620747351840889459591927085476391852851885921608190365109080260689326645554792239519726600604679827992167030292099309278833727129772010196288366879832279763826494176346292862712511224507909710944371863453212835014950004049891230365648985058327753401033642631011726301180961311198469834482710287760123673425356586574944380852811636583318803268705844667777811786810814510539173672502411334051315265733138213869857363363008677153023288660888895014588019673572094283917667405933938427721075808759686846043408198257909108014626538553735065499389530722799625723833024562899645910223072313605533318947406947808645537544461822759128238974960472596882763428402527151158312065264486712600837711810900907778816093452300068578606248343672325845951597982983658425338180686814039396007907151175200479663594025026318569455647129693543787301433435116852187842752290052652592791438582867592210389615322437477876339425513716445686568336934308304155064016230210350374008228054841338747410637166134601773646981739560972638569218719494295604760075684825516012824763887397047411966199709712075954534181253271025390483123719376053736086766580374315877467323956316206433367899178880751809955218204796609886802437242182639537982462073479798084341646896986319913773687997605971089669059816937316831457788664794111818659331401699234476842008465112323442082169441458953240725794785222171310841880529290917467103304456064599129398892779255795100273848312520066407635292685003177511617723920296160235200321525522803645859730562403790013188802081324572490650643712166660738915854258114297968017815008532894685553988357556579566846919971937686867915980289457326360405740231649644848355215306898714320079064162412565888953837630075726730801114601131250251900694584532900432861524066187262505121005766154394629582586582974020876045494071018720450672650257636590369780786918669566980430811370751619141656821019514298570233411121197127649492177196797278355326601462092138775278167094859968357861393121446530405892683197493630774402166154113903396449321819710782800508739450071970345345650950061526619878383001927052733543897550810561997506117440033173930456675593759741816059510210319897460652114169690529318274522804947196923179902146036440686021960142381546567174480996707445480646717440311714089465611169676636490590094658555247764227333865246718140375678574012274776610662589415989310222123407247408826712641649521048929788581652142622850374056505484308994290092776823963954959271266900454684097521264510368782097802907680804179305963449195662508117620514423436866343621394634009539663705585374742033969482507636779736925776231721959893839644117227234062455575575817062906564599133438452737536313784296361289226760630506813871344822787766229840172005850514933332538913951851266615204476681989932964666367179951666746088505856295195461546217058714925286300711788899130548573535142386724830736648)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428123561032079525080498797767195539954929691597082983310425,421299992195915426695535873540761017325672510038103477812705797290,6277847101230105617320683821278810520294805450904189183176,3451282952443771852393712571774077129574344840721423107854653432177866,307100955878227854523049164,276871759909884330202277070,51428123564025234878334188639024846918082195098390586836559065,295005647204103772118820058,276875449258699078823486683,24339961226686310358480019850044638,70455412472758985807693058785398695135,309521760131525973862294753,290167877674017455007474918,307098446130153936842040551,252573928226992393530623672071119348969,301049538378357577257624810,37488107697127641097451,36159672096968040817901,257528946796050266359768302,257528946796050267701945583,1897362863067482330909131857035185817162092956924885763154827267523450311891100913,165507384894864844945265952432606913785,1257898212318335824243342091514,301049538378357579942175995,3451282950033364780018185567314278129793181369921118070847814784427261,3451292827882920487938031312042870929567856622204185647653028329596158,15543241093599986743805645706134749273694098408203443192809345711954466843374084072712,2080014525801965721247528984259043729515785,100622078302701645851987728954146492858673361402424631838990984852180196978080654849631651989647729934,1897362863067482330909131857035185817162092956924885763154827267523450313770214671,3783299521305122776650426033427,24339961177118580614634365438305556,33507798548936882687172607150040347,2080014525801965701908995551081076813112605,5442013464301227563433993512403014267075601702,696982702600533162112558927979952511001896,309522350157131355680285993,8544962683097330852626506735910052427567581336859763405536949345287159330790745984843582835729715,309522350517465499452089652,3451282942601178239618333204003954719322614747628763139482756835714357,2436545286334863663238428173622,162183016791570212783386305151581824312,252572792570564106801779753887656191289,2069085620035521687802869211678606472684858,307093872112330767941444924,309522350535479910310225213,25475964284228668315058909844972862,301058836564314606005331263,23041778053986332737620790573933888,23041778053987071111786897221494081,824296065455731882819483475592368069498229138942209274698222396191875694245673513782816097169500822250819,252573928345834637301749856926650246468,304682957223349409549296966,24339961226686310160317237124539719,3451291182177495911199615372630943109619991281231886486237558529238344,301049243176385011509765450,25475944480814817207829395441788236,6277865080988801888273727283347908629111849911637716673869,5709671396707443228045703959955864164760167762,2822658050523853139839573468500,114733454310287781233566183637665365503833002550614,23319422840687685444952,379619974628471217819821401,388082455365773622042764634,213349856354515998466567698872810677601,304674101200849982505526626,3451282953449088996045770467757076395101917758843200009528598135219559,355440572648317116497339752,3525789855851890149130914538858,29856974723799454148540266781779308,256315592190391944733566317,3179143669062061910571241383279,252571494337839955330280902384207963504,231611678348534893279445817554979577388524407951748448720806967197734110406001,1897362863067482330909131857035198606773448481771081641948898468358858298050389364,28558900509164714061609924083754358,2258274672583627942038856705399,3451282942601178239618333203982176645162049957597386354115610598614396,301050276248127125394171261,1742360042628694017122514739325168064963968,3109856503562993133414639052163,51428123453277025217091041863834856323266951990148300903720327,4103816290599479792122311665905450514641462678,304674690433802035743040919,3451282952043042763174806544360162352990858908793094440690175919957400,3451292827882920625636696719494052195621186194676901559863382364825030,421299188653432286827083665747918597339829554061985027745525966282,421300393930525267031352987420688510544706837288068147623523952075,421299188138415009507896780950109507188964534925641003206477522390,12489756784877173872121638020992757299627566551,37783417923224175551961,28272909920091306048624151998818689703047430152432044740118261034623346170,28272950399510044867811059368286065511061287083094689414182046679660668411,1140867476614048672777764654758360060441581966501427005120853786954519787749816460849904920063]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 267079920813478236508134076642087843522484750432045109107211121744843502752794034243192633994564667095288600756495388821988869540967816566565315923761666358623422687519062233224372660937364016131267401694514442301552564928844105162691118181559436335321532950011079924613315480044947437435307721979305661016562567511863576344282488565963159115757875827464659590784948093832452079909102273727285881044023639551675648265843423911222888324242964006056282348560369553193351880765456714304561567768588957543133550746546271989896587137340611056890795826890690558244798555252080687685843770667753198226053790977070654682771310767291532976032699487589969517562282183526047000741281432110656904575591418798148747388607477660675413465424276494455761656566056111376336102937352658623284281676377228896088884462530845041078786860472406718921830574105515300617757380191458539082716199000561226431906697635775934988540669526765603020306383366052376171533863304896227034749574098395338047733371442382375566580997269478589568889349875253718487432406662823126901766006235048817677172023240344536350702576397653668425102828689758447461521858357600773369032277688735054401049475642201324477225537144251418611695808271132012586152746890182902155013382995739978599940526979472947977490377036261281445871535314969167919667372811216853004203771169676932913729092014207590217184026559231906098778099986411549639825241974548755989412753525391703012809806865693433290893712686165946330405048585282101765216487609323633367475834932612566472922408418287499283637105374370228864492960097831912629578284801790316957305349484585014822550437883777614658075569997954774148698561527778811766023420051827642475225279658281092569266061824418070157635312892651208617256792882229962615558039783741031671326750055406345245297185497512032404503381079349069921900203363108492423354818725670391157155977323422847953018078857793646622944644447011354532589224108440073960303460963254406350898211807497650175151443832182930230704724689334967661282439972704219056766541917770725243479603368507006913894722928908613787283179265060877378741866190953992268699992027365535010198813072755108218428788707043480815456277897438866261891463441086017580053319178557299049597455016493615198697796401681558482815637266456163910389230756788097319649603978478131663245944020136983036205538155642717242982476400686530244074189489394523124100438682807108239693320804125594827216862325972016623462705539360462442681615878813630405999168459253434987934312190449362618928027653146105281089569605033674870819418473046646828618307109931975163054401262115837908675661466155138337500445777412733289432764677554660009531666899252355704306782767495278208842066892482372842329938738503707414328043812865726174077582747381511398710898384172369325672804173903950115392171957164114508409320909491495970569569323408062445254870116935813769787263274254169045560639429651707297568844380792273721334395758430040758321703679610643516988152012833164204728529419211112411422488748384066189330247559736837095440916470831651703041836891419550733677647040218933998615893109029550384300973269801780852998253204021268444775422133888289996673470168367550789357557)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8544962683097330852626506735910052427567875605939546979919337788570892287219232058934243006555713,1611755414727234872059421899379363935594052,309522645737428285191497285,27585225986601521151314490605479516,573444380959084261746394966648554700848570478052187007430924623452002019346108170750743396392561202341608,26043881735236867899202532417644375,6277847101230105617320683821268903359773725786165570611072,1355848463355920025909220346250006740281218,309522645665315703492355971,1897365583239020421965402337923953152743632907200928029611612610075272765790889861,379621450331966111025309577,28272909951364128293289596147308743416336979369176088014393772016158025611,680636520592132038016979820284234238830477,1307904426673076313678909515884972622055165322685253394578484493929434653170388676214190712733,51428221703616476428857069908065350302934506880396158661732254,3109858921119466405711731140511,6277847101230105617320683821140157595688046237576061691815,421299992195915426695535873540759638092059327886977458299737122730,51428123453277025217091041862699041424148379821980563747874779,51428123453277025217091041862780171023876474778227495342942195,3451282942601178239618333203987621161734274952709052181260426251839487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 63432660323391997852045271974575262920520561553314963716406077846092102665829414357367623411356772475774137254227575000273315552815966238776611283891091553875930979646593270475642156342600364912697862505197863487184214127042306749996770207534583074546775654417748005264089627927061985395928693837673586919926877053220406228104070644806127229385276285229368765921319137930003326862925168467174640465499558346055347555993507121007359231940242439157796221566735507421964203568583559842757494937470095666017052645241300911773013069644297190540869513245175594972979895572511198059307257048219699926410698078830737923357588377637479486790853018212308325928103634293481755593375177436332247563298980940865528280301189689089080167736527304445803593123677392941460471019098757010234371802032681357328118402712904244179991494545936371440291819222154887182075742187705678984797788075490323217425863091373778157419981795090823287813600576777767745895104170666608645809984574817234802426459514037788494086524084967241973331758927315089163756128823314914322371796314714044696323791085568673303181391846069809391467713021564524679368035022868718158001505836869315575331354583611924948970023885302882291299706694716238226630033386401752906826335426413146893374293586177032656781528220504131860511927427559034713062737415836856059138651177903860205087875769347404851204076842810175897084551596844511517630372769158550935758873786255364425993451776939003568060607181352775818062148661603981537475468268223001225996361686322731599005005077627759063473308105228536941299872687164384875624447863116642134589911520536348259032231596753846457510777593329793486363528221867050692655436774200913418559710924531143151904425001502390619898925402458132191197837466389922228231632421748957021723671509993326206881565768348193394058804048962305189006233534738486997806538732938093493384986987204261697910951074678088323403113426808408940064611646120833685453907821483795448116293601366114254159840176535787168719252076961028449309055696811315294952355869746810414191352047047889301866455630861644853365270891788863262167729166620878426489730190985025113648053248914182303195092504311491093536872025596067032584871757792110862596063456976427325355861314761506202932648563563234739634142592556065262988972995518413927501832913288936000909201064732619953811793368263907709962046641516906331864636040785434052235611059944408483995326842573427315002154746414577583674892994578581767429687247232180152750444240737754691523342143286708777758801174588380749135515249965318023105229823302879893027805792246566384414611238360354357363940416716595867491100048934314118055524349140739469148743200801142855903456828736862343658857649813112249168288528869150751176832021781176532161331188706078141003402382106023913965092164370758999268341057285058608733241137571878239480591629197637947130234165398973)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [459410260233473144847771653,766338757474378127114341286756632937208265913282046000,32026394321216353249329,309522350535433719815776309,51428221703619034056722398988172206751391760375680556543682620,766338757474378127114341286756632937280330111638218824,51428123564025234878334187974248431276740551761651460425558089,51428123453277025217091041863591556649718505225277160876320842,51428123453277025217091041863266948936571956099977741100558411,3451282942601178239618333204080187275569327801233767602144524710619212,290170534095339431124183117,275659882268902548737271886,51428123453277025217091041863267018289019449932409606469757007,421299188530733867969564328689846751975855837672887542898859354192,51428221703607707419033084490556128193938209182278223066474577,51428221703620860933769062616819961357432655729455126459361362,51428221703618668681313066262442655830183581304925642560546899,646734719150687251592119979786901284339096225250937286600134109271,640152700921402427423500103056671882319165281788402967146739673176,653316737379972075760739856517130686359027168713471606053528545369,35421856179289668888666,231611677620542276722306134891991169885726447955111790489896110711298242783323,231611677620542276722306134891991169885726447062626343178936141482050063870044,231611677620542276722306134891991169951068638583331835434354629889504467396701,421299188236494724123313667885043960384877401433329733471281522782,35422018535405177448544,421299188236494724123313673330891546042061025074563067161779021921,421299992195915426695535878986608765162908420219810844669054462050,231611677620542276722306134891991169749600871897995495089842914250850111203428,3451282952242904590874297196184471353734028879145511191392959035517030,421299188604293653931126993891047490349287971207570463357519439975,421299187329245390578409814943882845817143228456697203688152672360,79750578293453622529387189516251304487185933680881085305727081,28272909865788852138953385606932515847214793963015869371631345641128896618,165507384894864844945265943636241459307,35420775183421598509164,252572792570507286845427869371210311789,231611677620542276722306134891990456196544550405869844135110750430108680595566,1897362863067482330909131857035194222045490919469182689168059070583637401530181743,100622078302701645851987728954146492858670549187281405602810351097641075957723817600441418111511341168,1355848463355920025909220346241205811980401,3169277630613869799247730157718,766338757474378127114341286756635003351695164126964106,421299992196014202283784101930165425224345655977181397006756522379,275668146175924032565717389,2466273990020272877568820816270,17243083781366412986741133554915765488115376843422361930432634122162188430759697394066,24339485793635942417332294083848596,3109777922941762106782305298842,25962752094399687247816815367072247,51428246223531611214516640171633444914233589858865513422039544,28272909865788852138953385606932494074460790972987523740514144338827160057,231611677620542276722306134891991169885725117834630558263210991802355175827962,645089214593366045549965010604343934200576384372647616864158919163,640152700921402427423500103056671882685628176775746877274113092092,671417287510505342224444517525261542319919075773491332349913115133,651671232822650869718584887334573336260126245385888373989729806846,666480773838541724097979609977589490804970868176590592759867288063]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8975975097765628624298455205022177936061017174564707204033359196665713365874081722976799511173668973776074979652698753851336117812500304675937195982129502032189415225251870028873340601905462460723182816303840256330575902234369786158716254738473170358800602374677080284096740633239528568604502639410307080993930136074429626019035892613721856548155171313549447902544652069737554534668802054708993173893489459064627993114562157480150450899741710325725276185405736609035637869403380476222997345246696191125047986575859890305631117881287720145727289510245805421544145782060227193216352636913236995499546176293270040492601783446289960392316357170775680840519571563742960160837646461513185726026821826154916586570932062295052851864445547583110076441598112391376203446359443755175590697853515586499701545048720087631688735831212273262590764023220994541000517400656141264205154995887482014839637067744450098869818462585579255233899176231603344111084985143521077319667365356287912874469462242841117512321554078401170975145764697228614821843267976175001175199668364135350646417538130374422054348581313298779847407615490601204789451490142635275388174928222566828810993645967619099937795064324043231769678255733456737300102522262127198664872555944381680395932151804888356705029567681100662264369323407505703487977755116950163653667217304881155602437732619788404510882361422518400272957424340885419870060888540821955767318839471848259408281359890163040868277657189971223525663429437428556490053785518758919669813879983996787710457385143846487322727718104196921150335977963396635980016412034056320819816401521523621127453041038102149941781330117851303880731711110451059441172975523369924109861694987958569868805213705376735927226772240479015131274644347137952336433452793198205574918726176602378249412541061232627440875817471457861515252894558842227374335688573320942620293215989350129439628239456925999439380161123947495813047823418317913960829362779358353864281587138345257506980686749949556787742118165285511288814404947470308734999982126670112926380887309362604171321049726150466913950704385504119178158505326781349462768980928472162428129369208129838895296048937915481427980714696523889563000838047430606474003145979482888278136858944724744668244784061311086310562074982849623179653174135198151584399104641859080326265028838836678819704197051141601153413393583591312661653328562288790042442660317707072978707910158248452374121916812753790134200893186351964414264974334590668472419551150858405197108361682726521989217452202754889012390924925367517704857081532548701913300667355921998808877131666567245995139541873554576710346091723030123871154336446547546837927463009395485029034849150061936569067889773859742488419176686566148123365854769222039564243652704960388955501401630380880769005191174447543678607149595284120576968045843150522811062791971163556354065168946529099249118629065891724107022980186024453021319823456539739334502858764326066458344169196044090898687722757691324978316399410075052267218948447142087644290859257726912592303765062346805741108153803632944091064327445767101621468295148822201612871959847451768259353152626886396287688193)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [646734719150687251592119979786901284745178037788987634399683979777,5338490739283155924734647397044824770886452073093436192880237369797122,28272909865788852138953385606932515855191054423172675569023417248573958659,28272909865788852138953385606932515855190161937725364609054188000395045380,28272909865788852138953385606932515863167558420814456000609089304866499077,1450496945016490339717700714073629093034472105945272899991474223469497487175760497951427930630,231611677620542276722306134891990991457978146865920988094266473593588716710407,231611677620542276722306134891992106631367637706099106795883054286828978743817,3451282942601178239618333203971254374825967429548287085864011549813258,1499385808448518005788143410595454169194003364479908821567758692088428092737907719107991480844,28272909865788852138953385606932428733599634206984306874990165632355543565,231611677620542276722306134891991482183287465755515464986335101564228606011918,12282968542810259503416470819597960554036932273838062207374310436723635401977499739962964240673295,156175039429247254452044833526274576138529187841919506858540107345940788936561801955191312,127329866336246294567383926151842660122631126730733319816716845826807443036985510003878418,19489294688002412224991761384680459231960256664980042843403789804321777229129822382612,25962752079892577412447866098559511,421299791328659894321751430795498095159475103688725218919982213659,51428197183674303506073172704528576069271863243252590200138271,30830530399284500837718460707809824,29856974723800044138097054733085217,24015492190628864552934718363150882,51428246223531611214516640171633444881583590610069560069204515,3109777922941762106782305397284,24339961217017412576773608484186662,162184314865784846490311425783475120689,208713946784002256839533280177427556944,3109834742898240070094595467859,51428221703602957360294906438081010456084913776794913188260436,231612120100759110636194332198863597291721400495221945893239337453498672261891,51428123513141593873021471974068850970524791387454781881494276,1257898209957242648199701637901,231611677620542276722306134891991437598133281005854701145086902645000126769943,83085188219282875150287780710198848365,301050276248127121098681199,51428123513141593873021471974068870816251046181207313858079671,301057655846588688633408441,23042055367062242984571076682066874,1383048447557819633495620414372115571846075,534840409252845240725582075373001450366733081375197766019802115004,421300193161421298520532082314066709335232694560447596439305890792,309522350427393520863947753,77103905656923706592079835640368344052,421300193063170959069320316286021180470004106951741350950749514742,35700452210098795828081248441788374683533799935931130183417243068843825358755760149112610943704855534106832008293565185043455]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 56422792256070458683623855407737885077987220485321610374645713234806108240275054545802148888744461972970621850257060544243365884220805753547727919510624186778124651433034625041357712140851391253669548715533903329405521309834776162333532386521499763324040128158963925086771969156294063617683323829671873717486393178922609491736964702310794887124418371221577043097270638344224307385731904682585332351284229366774570196878395411267081241767461096011035752346225971080607838082246669539243540723544854231266862490484781497479344607294996119812498414275120256453621560699667695571864391636045688910325549422434708405792917966051428943738879950645485629212683147617013273760066723176252467836966107593958626429780085601101021709306273655133729116445146889172311004399401162456423083796412367695537651491564556799344864751532042746197029389313924399993814089118608109947845217641357774717199833944418062563888552348618448115244358540136366578395792698217821950975259650765964368413413404564967449989455401867726002202690450870636282937848050967725957887408849516588332906305118091615317903391340758366240132843847164047180931156318379848115577913370098123186556656248056252902452186281184118726101076377077222475982825624837651855937340124268958722846090372382473086110551095902855038423106532515632094335864528974777585042478631270473879063163294182170677726782363840656243671550544293373358402432365721763297313933588437094740149949995866691693800417862048878536682418820872634808996948105991036612074573418818696258110336296752544021453316077153697290605628506063114462627713633303372300483577290695907335563201689582183243231504399928186635211703214567890237476924449558310966898891303836935799273474107708228551360782215947160830883917617592767407697360131839107990930616712889880985688538558655243638399140965999473030464712813334756919506160425649914066319154777299100511365784813737499011533584269969640584303371302449259155586343405884032470660301334035548093363186375401862952757470082593067753884673073377067090037117569976592437575584574726978597492299935420759225191126751072341098924350393263298127582743023609283951508201009883795676845549043426270265786630429404390092547286341058086339834036924271335344003393150380027481262584925204869215862887067634240348470922436306944739371689902054774764437219811294150455787193125009576289080434230861135516139343772174129528797785060617760585286991241937679858822400763096537942928498240645016612796860262357167699106589010452692782365121377035994043417073258868478582241056626268959428702864585563162460452479938693309314694441478410365547399811255004916435007756701694755923661434796857892111496777779407601891472463878480641276008880005310902905759407094617315254700193940044753601799502548963274388380745685897940863952186835585540226536843956079083271362773977532491562523628391977725737131072524193809056363788174329948053283106177701639252741199476434679164337788782099366724373777537829878290268734914334)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [127329866573392112049092486823753273834863387665302993215782925696639534109088280025541650,28272909865788852138953385606932515845885565967230951875360016898879269908,51428123552052613465319431268323755991828157377607342381509654,4576211408288328728,33059411797997385591839,297422908529495077502528545,2129510768263911259776335064098,1742414548765372492122361965492034667031591,6277847119133679091476862560061291575960243804503414844458,1206052627856352009365487231464503713928987231769446237515072817547192266389316555964018502702,3783299521305050683868794793007,19797889998264751588655474400472112,309521760167592153471822898,1897368297558592141688053077021752936116940107109255139990440910564091252960046138,85080734083975371739830841334800854075,421299188261080506579712018941664293011768201351032659863231441980,421299188261080506579712018941664293011768199284997323607761660989,421299188261080506579712018941664293011776665159935535574542101566,3451282950234771509901000859170113888352424923388620492215653107674177,3451282950234771509901000859170113888352405111512288647672737754262594,36749337333016076430409,37487819466751489387594,36750202129710532734027,309522645737445873887751244,31879811257309774589005,309522645737445874961624142,51428123453277025217091041864321763009531222492708058694593615,302267762221753456221334608,276876482852898336198143057,301058836402119036642307154,379611415068972046080715859,4090307440055771812398194142293,421299188310117367808974731077354957834127854892289674926776822870,3109856504005696967994166815831,3486192698523052831414101716056,30831778362528642248748757804821593,20203538195173783657722684865162330,3451282953047378942051952654695328495472363824806409358096140828847195,253908023169185268706937721962045549660,165507384894864844945265943631678057565,183030494195375733128435474926202901509941592996100290432632430995976163094766951060122718,15543196574248815254807608172832355972000334689909802192299940916312640362221795191905,25962752021863399948954746429090914,153552027870888401300794467,421299187329245390578409814939895161621872583562881183648389704808,3451289536070140663967221030559654901007135135876545918504587687275639,16950276013910804280271629165074366377573133433,10304583255039596334212659381972396,421299187329245390578409814941889247311514235374666489042436009425,10142323978210678118726260724510163,231611677620542276722306134898570425296561124280923056241773660711458291232233,19489294688006498112752246344509423904586015691971594205588139978949452108414933872117,83085918386032233683047832667863657974,1307904426673409798514636671520236944169793458015957543588754291546622627472487614604353809919]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1038771376401235068469271291625803388587774314886670651749577827167758509329364553064029892921660446118997219294525097298531470782929905998810488286584162997814499184985459044262205494391661775574532891134295877324332421917886387734982005984125187413168940437498777938646859523122383345361426818443093720080028176538416220246175433507865895415784561983420716320520088479800543950755605143577702777741866858682563255894324440647641066418679069593666585449404226069771885914358840078779967519211920817021287751285445634113804885641894384228920151303682232403889043072697982554682471911518493115133232970606794970519408195416240890612061531980067700513802751142109738793861620669817977980548822448221462283363635107731925370672076734921973845989958281251843291110451258402301554270087343851948853061944915300830642497448553226104210883429217624310687934059424935905632720268260766980825780604854330663210815863100294952301954676969145626841726725529519873991055430999862670991453494774296303639294988088663934640638017528590405961487543614659468035469175501672178368116849576891068968600788847205926757708529405476056609852795203269412969108568046947135483211900000018972867131429654771029601280888260120821407400540282972689693434331088470076324708267467251350768848532382034663902252373932971472000439326295454770194734240513756148436775305439637409212918652741784029957930020422814468362484639513132771598144846040514403830635951397599472204171265440576284729965045347805839683889847947489717348308898384063968392465485920386937904330887915811937865115827271265347726724933574551024086926746365237388163919156711905169383588356606437187999986122851776468485073538526620251675796369023750240632830522845878236948072134893112219730953741188597640844223703677650977098048470970460301310742678988175296204890526969905853870760501703378043654167610412681177872059946411228063815443623393559034460475178336727590181543162561602854871210389874401852917848628412439545445842442661749461474471862070506453741782620129225641308553625308434787957817915745000131235877361464915487485158720960905699434982892348345942883450313867448737897595614943119609945863196670348029173163402070422247988077650098803742930487929403723797557291687108927155487485169862389568851268614878752124476821902138322140139403441147313879248493468516862268047668014405993179088555653599527604559991098780714123588746446833631062668591577046141606078578468259126461276084739176380525586082751077300037386210223876952365231303972749085172850374610946287605848633339939616159074685934123680594578006503627734704374391294168965032211515589125256269554735366608781728480944691293690359150793405109135749172547042481401690173047181224215939904661620634686553448650006894003657015302740500629549184609668620492282411960680520880853345948945020891625631035780741866664046354712118826062209478227875270000278515368272857504983911868676131313160844850382661382029072708250747887158144032239641535476552746387572556991132943432274809128665862488351043072689657929951301692342070179388967291837767484894168701486884307100929)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [421299188236494724123313673330891546042061038061178988044651245083,5174360963117194438887455758878790776087785003,231611677620542276722306134891992106555143056583952034355709941466631295118916,3451282942601178239618333204003954719809412385165886340990265212186303,1257864355311818869322107760332,2080014540567569833150925644613477519568630,25962603507745050016952017342148418,51428123453277025217091041863023560037054059272797053023858500,305892030635161947978444614,13203641920893782702312004390577990345501224779,3783299521305122719464814522189,31731660751601301827408,4103816290599479792122311665905450514641629009,64474454428924465145944010310200110931,309521760131561158234910548,1524632500164478726214872552871754740674394,51428123567026429025843752312214879518038109039289606263975773,37192960009647294951263,231611677620542276722306134893089526395167396748326070565345856823906351886178,1222348915667027898055634796971778738800542225196776854625019482816384396811151515290675261284,28272977359459725517694386071449877172652227780962346106948808409403535207,141255342336953655187383366081869950878640436439591410596201680319605843543880649918721898,51428123564025234878334187974248431276752505359904215562891116,6277847121326288381175794381681682482092732785728653537135,1556422815785883616203659889870916757703444482791156738918464214292382887399669232092618600305,421300193161421285001463520150596724995406392869354676558215688050,6277847108903167630160542132635513463424639514860187463539,24339961197672090489566136931364726,23041778044314926414897535674625911,301056327482821820817911672,51428123579000512118901801509302654484768362000517553636421497,421299188261089491161027510667353950164277325586339710246597865338,51428123453277025217091041863266948952287991754967920371740561,421299992196023181749843862997694868535144390705765373553987727285,127330109599733246605551712650290540062425137721777110571326818467583965459569580893450186,28272990846016885519917757399304829859787608248266706860437240162592665559,421299992196023181749843862997694868535208468939401382530269491194,766340221563206830605399767268010380422741092889866239]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1219885822387646405411277691395262274210909016696717172297302214005158017549680235574629438542863282949628780072864803458023879516155472027805094773365322941670495732815112810405167593579828850156492551042513329046416364665109217400873912514744939440177067780050963215188789152898157483797457245371258823975147931049242110208592061159936300099626111556413867381884406756427333904765576640700560359397739733081999333979008946127784008567948224901362281148449730645200894690801039126830556227473418273003281278452868032628233138191613889691199689333493131905935637438575058544885652585378444225762389155608836458495431852646978847328041896224439419484207636258938487346480238280262342410117846750449175552688802985276651725031719063671411544172964364939780739367435574699715693901361558475852481693167938742969355977514262408554177330445582078901064563483773220726775055174312071102740195770556591592157882174514916005812410975926229811487032634575834993455086268864294186898942912245814592825715464475740282347232915595718142006381864317351464317275173688968626020107810713467966374851493599771099226334088563644483262491659435697899839317923974119342229398333925721526114080795105334985710364801265206435237239022175743017588118894368446595779688342026506862702245711974664657594167289926679858895632220119473614950977462228449320732805356376122543672156040666310481821805260430215869913932750717196962698899554899727320049268118786591514504334766978534047772431346907049518659970384604786813661147040875359289537908322769908514088888889682102873961500694329739563925950487967134262362305680846429970819080117394546330476927527078151878928004001881329429424361669063473908693331155048323348190932778778508824870992406852544172781607854274899097335465527257829131689067045937165266658863817249954039721553103891486587109358909723255778398269862579504124224533325336441538067564620943567886820356373479426295205681908007218144043299200469662223388046786355803736606365947766013778036603418632755829354303228634324715273760879664532191763551318548282077148345348066966593303628461741243037499702601471226419836348359752473283475891554823308771206428105548517536671227042484671782704231003775222949129707861144768173599913178618537228240248964181713934019270432028403037346321192904571501865564590108424177434260641645698040154108136214731675692835646733356655276420241732711169125930950080244912206177415471832444943822291763556057546219672440309527649298222379030591443111418504330708674267585319430778347952358809466735103297543072821986080770011467352926258930757575142139891916158479575579604779812985507808940642481956977061331276019533536004467161987157699863839247415200406516062762548417407855812818874528925416565397281033918348100131298507748828080509430479439857833326607960744315520255597476313624408036640361742827977451554554238188859053521542953575116878195220612988899683226260140782357756850849860124184884017720796911256846580458889457)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [15543226268593730308307022245002903403925727273143854272503164724702136674989978333191,51428221703616111053447737182335799381731493006074874700935270,43204940484966876809023267388385046633,3169280050826692269940902637675,6277847101230105617320683821298617560923371535302575173749,51428123453277025217091041862780171129053906582480957362417817,51428123599958080668832520601226406895426046884595942439170203,1897366487975913975748025350016666762611184995466797073043963799078057638252949660,51428221703612457299354409925040290169644537102092104847241394,421299188261113437500961022747079289752166830874244623650838720816,421299992196071084293062846857085633015915735076950572403669250366,51428221703602957360294906438081010508068724020223963673932145,28272909865788852138953385606932428728947336221737101319826840921374634355,3644650234838872560057064108405,51428123567027525731891125651199733961591321340411747368874359,28272909926677542588360858039295350772744814073869082111863074380080656765,36749301304219056877950,28272963879486392114076847038931069918259528047551190187596715020017119628,500954137036069310561805299013702625374606,421299187329245390578409814939895161641694138384940460891882566062,7009756066531114271365488139518770059143787375812341014675196171118045518168859718345931858599301755637248435,1897362863067482330909131857044189400184609833071526042544360112456076937120363007]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 9159532901014386377978776763260490119643627846943943058165256309877733297874898311097651392711570051539780386024542332890668748945268644561853317216335671389629101119967783926227704522761374976047868348127838988811004894016138343894939696155454661525138268170677266500433363946837478921603860144243498988755980954041662599033446937411449419708942711449162026669454447120507854686583330835649678364303602288127828448498627929145766624515669828447384768938508761734352639947938538373866746702277958285843489911793392715170540791119338278513334121778049185915019596867796144392799905024293933272323710269870750457614354350619201915078608995074905488489187130445167212532696355682194009820324141247932122485109750180438880586039858901007244175304029126091619004746984379899055226329879700740318522434019510136852380708012847490298875549699146861904982318823283517952471060405821142589474005929195667746856481738522135436395380048870155872778155506086899530190637929638000118470421652005857008381681024394637010425521421526626142169169305066472276428816677083026456103930189411091878987754925757281950816810577516662773231720123355106175358981980509342165253984006782327916056639702892191271393514441484132451570012819166433070772341964942787822854038738690028212802861691008036603155519808302817733702072886087096195779858889672676236658325528515321287505682832170058144868776965305182282092464210238662211043062145556620791185001041493033014541532235519361729261585942716069254604825760160076292791079172984948838730790459053801107279791070398991933354449145662201632146175177880583328715425397277267608459679963550529762813239895841915874910854187913725232235269848936146754449866920991472854871888660894089901088559006686951633077326060869706472631634547369231179263945529667070957738088984010556329599689777375484308395496440715360941343890687453441219835639131633782559529924267488876338870144851478881317537382499520614703245182579288805461039918664365496100469292834845356446139459015778045031165394100992649920862442722054890601204916577917441981352465228297589604806536575358538972869567212029851955774273114514064117618339341222707884860329352019459698494663048771046720504751506978151343687369884266206188628036810627477552540818985158600230353837675327598262717858737701312738134381352106714900527591865322949202353970692026049173557027652348067699240876173837872909673326611981961810389665382802565891948139657101412228576083438317617051023252237039274291649275339068034649418621316016443417683316321808198347678049136848966147762969508267295590148248858978317511747587109654391973307097057417095344113998577358163055998292425325846314661822869311832211219895372995231793946635441469790493447550871946297443949941522685635060943780460761796179474107501297580881990637755812913196399597818093649222248876205746328243701378348907589772437393362790269644)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421299187329245390578409814939895161641694138384940460891882566147,51428123576011376341165676286459030911369749607533487722508805,4817527259872215459177427962882503084426277440,51428123453277025217091041863510367590189096503145472528921216,421299187329245390578409814943883332694115317993561783428593922690,304684727138066730312479365,51428123576005894728771117264214004282306372224451862768562823,275668145761621463546245772,421299188653444267121558693344482914471759782608617238495581090461,3451282950033879710493268803624920748625986800228931563778592348222113,51428123567030448913571749045281126463542500087637951281803941,28272909954656544287890353777552140060288557403245916334386017250850026154,3451282950033879710493268803624920748626075936751595460289412723552939,231611678267587579153958851634325140794092065571964150596478513895827888321218,6277847118769775504101322721770715562842062847216169300687,6277847113287672542153250887246567961573488573827985093329,421299188506213939315710106956111495333718495858739993931206800083,6277847108903167630160542132635513463424639514860187464633,3451292827079059245725662754952540216067118095843400425040380718658490,15543241093599986743828690002041258539173790325399079915407995045041628639447565120447,51428123596949943764124768915540954017811456937277088565474264,20771683422316459934362984196912090,165508358401004587448110440506055308278,28272909951365534364078322763799842633165992875887762068709995415453217783,231612009672810970125468016435631773117238145242553646383022689869716714861567]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1891821410299275367003718233113769310730474119985707875825141548283108900835713738015242720485320722234128441010622197972803151564099836140382809011793279318046131187918318036204419592515975135448607629798660021016324396907855092105037525586971546039892939699037689542445913534159337169569072178721136182544836529681929258773984115093965417131419155848477098722795517233284772344626690061580805561934255132111610188148723302694963985201794750347993801680251269203368373005717565483994737838071968603622017520099635679328760172317267429308205575911739925125678519745419399861829788936729693777346714215057963863491783779718354483229032038415271338034786104990479308033224381839790016102104141997845783132061667879761421017771351011405684050470512784376990706286690199154604520814691112593301889806751763970581705949422958343209879717562121730978525012282512561504766659174559490654473039165998315778587293739866220972385822509544003483997440874548881873364945167685135516270126111659094566124415998155795569228584909578069119157173499669370082869628554789692380656516937753991238796411845276596804855844514744637444334150238901312047034766232419792305006731331674699747383134166781825430513626410103834076045858630106361751912262087978324080989374542564416528129300070224992699268230136622056042752525136915440570427218999960479433671716093981103036097204989132870440924255341511459896612761645257313048594013966300735078027403653087710836817956553679366350934300654992616774511848274533473804534358586935751527779977667247016831554272574186876360801846646380456713343550290579825527157280698014102565823784522266546412797701323685563354032561700732330222930728314235995184575316605422258182168567785707268677365942525980071446495870703021692072451041950746636780620732718319022982842554166465113278520296916016793428461001106715824452690737657898403429348307454948706902017206313794022670037376919790090726822028943643653754131302686943443278481158206764032274235857192299307564160984758793157470208709748759350538927320391800622231319339995592472009271778971183711848846148910126199644013751865873151258677542902505906176117543113128726609771909519823798874848890153791629564395259047959806227669260944582792366647766238327027877568552637059287767539086498203496215719775771916189347912835257991430941861251207472552579398547441949833273506055523374086319318674102014450576826096140740732629504028449318343651086735982353261267399543163115569696362755888523402780675995857700837788543437698548127875331378785575002727930046894313233310818810854302815365995020633313285786339323372793284498586922944377256025183352400621088226234417443417025477566423580903469608375363320330354999265586193926754318470173240888575653837539024670080264756216730316330084206856957522391713306462346876172127145775007892630813832589669693542828128646654903796643711804865046152737775645650466565313948340893499164986681613644872041228)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421299188236557581847322852004330432285628306378649401309998789639,24015403015424706445376279420253317,149212514119510241461869482052219084320245907261678464093621408821968136604798849901311175,6277847118768303682144136830510370361730640993412698780952,421299992196062092769436160956989123469908902652670207226570257702,421300193063170959069320316286021424156027372886720499922150274383,6277847101230105617320683821110443414903822131797097887057,51428246223531611214516640171633444881592445155317936028562874,85080733776914257448889236381496030651,301056770294751575146149311,51428246232531903851026525685652242744262871187287404415202754,51428123564025234878334188639024846902365716721542638536144326,3763492480381408793662777603528,51428123453277025217091041862536742565878906456015176683238857,51428123516134749226275161150550056967744843244549789444912586,1897362867043211755894534209160531036317139627034322355573719955344073560893076941,1372167394161502905825408445304825925383632,18499786111760451003080585176004051,1393966072005861603024132571674604741932500,766338757474378127114341286772362402201034748481943001,421299188211974795469459446151310407999993696273641741051734439388,51428123564025234878334187974248530315583901388695991781078496,3451282942601178239618333203982176646135526346887937266209115891217907,3451282942601178239618333203982176646135169812902625220971618752181750,2069125489979346225619095339023954663618040,3451282952443771846406670980627211962978480926508232438725620200814075,1222348915667027898055634796971778738751463451753729738922476024509175183909384944440975406588,258614352356864824762147524371366176296085704645425782629928891255100185424372553162086652539108784928662708786005604876059325951]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 51536873514414576145058753054491824048969381246045996078932618735648469320594504635135343827084845641821522200321025437100302630805984768650495766059505940851548228878879901526320064997220624775833562564810786007605495187243000972577189657910378733382215464425998558711521076893264393997251510738171246454024570144589782409781427693566996145006586216675865282428332100227975137091528189394631627748842274060297049928809409585116812923778504457213073966930700743373021952809170443150787256139445230883725282463218847053439212410194296232360355541434973520858092763397369645561754120170559357671690115292399678422542836883940347171315578524186410510101349836550657581090921567774181619601428448217414487715781097088405901373091812595188131629498678937584649358732651700459100735123573900608717769864031797399081202832521926077612266747898451580156840850026060819188854302048906915145604647859259242187519658610265437606740784715827654717998040427332646098393664401288023839177796478518271811786884971166905916607719655172365403050445390399020415619707690782224459885588882349300047430205617142088704516488776331787590153502102878603591043820738917312301599835156945116348853796024912542256034323896807976406671078606125977697683302549541413650051363045086014666879298268669738411185922854434040528139400037250698837509237437940653251504889904355757357083417452724884231153527771792766857858781402370636537118525960573857393477310811008019470152557038036098914227879880324099010498206215957078854497856944624766480589441650112512025073337891843753124754770273964329243713168894546241628577936806416926806785934278783231396663927434349332542763063643438485831633209737515221295828647545405832650476883455643429078012962413922429992021742832608361339670524729312648837281641143496513170439587577548156782252296509749305751966219312999794049113202076908004184899293823364394721063928112769739041766257508642768902838583517754938055869005423375208136505219797770117334349480136759059489678716305616768051254644365162056484492980527683939132172898723372051779754034521203068388164329623340928795529797758873992726137910045391531478841429143921072307284311575434751338964860798717707966107287568059032818201261165624958833714567443232242884940407437702064978013063995875142126489315844386053710970787591372633135396085875525783078615885803289864089119845800026660052975633973189879990326388670655268308335460877918196490284414779717434633521628596823375059643542446096787090265379462091494405414483548879936141628399507607544102458545476541482909198442363606517070278801214520433141337126820900314224820728479983167598946701726459005891688866288073523885987115158208185059511418782813221128259181726877582800596510916087113929727079261909408416681735500743813115610908379806875430000440296620706072182361240335433846935974213582703173035795655503729159933822401796901547836610053406534457236762054208495157620)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51428123453277025217091041862699041457998302771190180908807718,281713662087026933195388456,421299187329245390578409814951859755354074624762922360727013340713,51428123576012106110729773601616369927122887518381275448522282,51428221703602957360294906438081010459711691235638800712381995,51428123576001144848449791829729842290877515395733855954449964,6277847113287672542153250887246552239044579669702951745069,37487819466748268164654,25680894418060366624303,421300393930537239652766002178059211477157425993011708629942711856,421299188653444259448496680505289298301990693527066893670503331377,24794459805046875272754,1742361375101885261485782379882252998784566,421299187549936721815395464786352077660841444057766032859894560311,231611677620542276722306134896377905079163258921691997508703044290136580732472,20771683422307752566704254169953852,421299992195915426695535873540759881510733496618740122137459078717,288967659726609860668208703,51428123614908875883646903974427833277287991451633433720043075,6277865080988801888273727283347889286298736077570921379396,100625282425879877950912618361839050285554746833275497987516728546747433425299569291438360795928114765,297422760919493896913401423,15543241093599986797748583336342460305007045046873171817171033227030805397059748673111,70000534785044465545214222994394558074000962681974443135119420328675104429902254584434748532716385886,26043881732821378235887833511900820,1897362863067482330909131857035198606862635118375171567164938847563846578208683698,51428123561032079525080498797767195568974314558781814272341684,10385851542738455350479259406710469,6277859094679567251857878296526751296155003735031310890696,207399332779455278594049205085397122659899263968148221900449361626060248966440822200252113,51428123513141593873021471974068850957226607371693860959729363,3451282950033364780018185567314282117233779817899351072736787970307799,824308095568573995529633580709211141060018711591326666107312803470209434378725268033800714591216731764457,3109858921414632362676747089644,6277847113287672542153250887246552232108495804997080889295,51428123552052613465319431268323755990618936410087533853980668,134470818726373577510084007762591411235252374517759]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8317439616556274903262042449194767990780053033749138166226659919537899339804480107401126431539713334845454387252356836888967100401933697380456170822933138042072069656464469882682078888526873026325870024064363491331032754256651232158403754852688257943674550779499146813971912065687571561869312022808363334600903026568610646612164537580553386856228350450066911842483130959811062579165137875327920808754198625571786849961057189275365494155978311915184151437191647995983629744051852619925319130230564458776387693117463779819176846914726602517507113619463710345141375540932562939007664556625037651599901721544662344589734925534086554822818176982784343354352296459861037116804723250593409303200865283717403504549858038169308218313018342878557719488242197433238221853666646660350048163000574878643965267509339465651544062798228806282300059819210621060010210346190253570440762081316404634894635627947305981477015822037428947551094394293320421150681902581629447972202304094883653272150856591574409045973292313167090638154847098765931270878226867710973896137387040772447602740237916235988782980015583600638751396373810583239710258488919304236432250041615207108348451511634283610378236269409324227120563721965390502565353147839784170235659651862578840960160942523513703742967522688167054786632884285444061838017785261928030305801512113745213799485653162875863514179541330843004493165369579253700664832217608524740561219604412618766680036581610084350582645189605964624089005023616808477960660787364231301807651034510368912476457473631920443208557336819995318028467558275372159311403806479812373346916785891767721971281910271525422937862360203115219244506290660545575519941178007486089882622050729394854255959874493095565111972788006630637921607840951736680536702992828729794773951714703468475142490541514275564434018901842806241056164888038429536045849085539155112200180982633577930716896193896259220041259824422125339804100794183338371291857373110325776932899058379876601419568690586695433421578990277988962211813427832924447554777678261673435930155666750734171383136804353054445391978364652325633586944633194239358897994540565677904502326955882695917023010720895918359053386247941309690773776880026906462509163147936164251257589515145401508023765956268021712259644558246514619054660024821485934148265310132164833149611786098208071654295176922583569075264021335402199310207846490073491597756750636739018402651670592016339523506720754795957171602488603077210142757590565140236962126789700391446759996058490350948877698054098101813060928173643993522803894635655185515294614782036705844925002627224229652037809550596491228504977012900813816247884934665895918740694206776540608265430658391034895871386986164261943268798953243422930471594630401806516842500298990500896029868059007140877991758079452190284008940662513402014390403518606816044307898671630602128792169720658538978614911714410840731025003317828710464894633632261029408128630161208107394835150363150369578615732204444985123959525022695545258452)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [766338758946249089618316758697088895521056616820422864,15543241093599986797732127486515576424814769452184126957458388134238449151798458366165,6277847101230105617320683821110410766970608672099483433222,528258391023560416556962198642772047980342870145896561463088036337,270822701449194582945217013,35450820520066168894439082196070418524495927927906577202897230528192100863]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 727338440000906027967595897628242199171116430778690878869913469752868410706066747305257006840068816749440347913134282734146549038344382811859973469039039851305954897506749783410292695662289531058374042937868841947005342643633081433381559735613469101684300900165771623599475299714395620959692318357965463200520610037706627011502841448536182291992707157008784567352888031445512474258955218363056817154681769526231577826812152710899053841281260311914983984028333667017449144404688347239635226708291128968046499954752805397151963890141773986747618216257838951580190847483546064400442395337096147714278793904937083481335569258710753671888649901246246610961237638477864827276451922658472023441342701792316745751837022132993015189942640491673775963056297241303545862515236377963991336459033872929634325868973191959257488262912846585154302880037677340462914706085227673335437460185741171327763140880145147952630717766416239699342436802199230014060577422841704542283149495801227245005042667457900508985293960701780400416985109806418375158576772221599891010979266604864095190999886105576756355766177708461063614129742594980220757008941134673778310057374009613316399997170216127614558359412254271313004019204890685860306806908755660527095757124193482245991183063589080625790545445520375533756486961022573412155022023057779345749205698640585137148664514455950354311769061837454075178982963537516093700799216549913276572407038726763009897758880464802604020130976849878021558852632650998192132402761043580041670453893851011138886036927358617807455799078354824051472180858053828695538270881497112183474088923891579679808124349553642186300031356394462114740824536893293133009225161265250595073846413868604059450606054334631973920380664141342092516216106087800005756629019940740736131749355203193233699781474219248049416876136490135263491412578788869099678544099593754283706470338806422121485853555685108910786625617682846701733906070756927934040152050562603074287545400431585784821763862449099243128495959222133057505820367942392504677786813240473447639202946590085693319861554744332687074207163091781526290495581889914223869349442530444724487981060462167798814051676011371950401496430887360245393660477469587751062047556839833105796264056686579713324724876215286951058944477487219793570612617542374505866878848757919543598848088088091794968596443519043259614827569067714434931999303534293117991839931089417448361077329228183546229466778695948921033685969940785482663769573015600583718954604478815205472323839974215930890159761434815136060528709440631395640579310712501997444892395936411889554649308968016663943924408190216533845036573489898813616661852564044546432366182911894465730032224523167607078166533095956254125496526688436403672160204693338758334559927675495098760642902279881789409973)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93547211605759048720012364106034294092805897632562]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 307 s21 14848 (Replay.Compact.unpack 307 14848 4227678067585346199163955165271562320487122378233749577069616202269010298389088496216500567142695045481508462404695643700198327582256191997330061077587238796330531081258900332292030622322751337930389996559262576174186876786769946461206827249082512086085797340272870033183233080715156191002523615158223315877875356789227341839802361776695081675073849159230525131505822823283603299379185140642562445534654639795772718509955033808612213504140662826748222979391101089920013168084219599818252210104998743358610064952488606031080086913758303167745916227771116327730175448455387631328710952289271514476378836645431751512178398167219851460160605879455841094622614495514521654328407313114285722079776105519263676144851229099075585327531374159268871876414189618894564182428696969589153938595771811628626278008773054460020341036126460206062862005824825351067090270253384838157779458569244773787248335827175884897782276919560695681696165609322093446310952887900404753098512336024119659261140382581845154346702973440507046762638578787812713171420390060096473873911592449145547441114786021592395476931169168865993525092869816036832963930550264857969890079694508809788789259058943014346029024859529982958053783380948810774557658024227690966181234261230187309536223620169410313323923035332770457531169653841584513956534629274464818052181064521777647474268968495550877119145489551816042909933092168395396075986461739838180200706120843495266820308309590548192978091582567485516779534302329897725589267495279664209771220484951741718291465607678614574027864897277213346284538125198053325214903422960272885388991845679862941743747228978012725273274138842427701650143179529392666573320642285044888175175621)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207100458593032050072800881795395879694794695432982367305728 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 15154
  rw [show get s22 15154 = 116696714934482728207100458593032050072800881795395879694794695432982367305728 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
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
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728207100458593032050072800881795395879694794695432982367305728 : Nat).testBit i → i=29 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=181 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207100458593032050072800881795395879694794695432982367305728 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207100458593032050072800881795395879694794695432982367305728 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207100458593032050072800881795395879694794695432982367305728 : Nat).testBit i.val → i.val=29 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=181 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
