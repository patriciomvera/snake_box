import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (leaf 7379454313395251101828))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 95117487743109)))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 96217938927759))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 44532435656719) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 98416291111043))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 46731190542357) (leaf 99516071190675)))) (.fork (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (leaf 1237015))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782210711)))) (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 31338296188951) (leaf 48932092846103))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 101715094462613))) (.fork (.fork (leaf 101715631349911) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 8043492070650799079562))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 88521357615247) (leaf 105014166282395))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 122608365592727) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749213)))) (.fork (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 53330676293661))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 8265006124671624773784) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 98417499201667) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 95119098552483))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667)))) (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 1368103) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 127004935774371)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 101716168335525)) (.fork (leaf 128104447402149) (leaf 101716705222823))))) (.fork (.fork (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 90068884532266470469812234) (leaf 96218878664867))) (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (.fork (leaf 97318390292645) (leaf 130304007577771)) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (.fork (leaf 130303739125901) (leaf 130304007577765)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 131403384971431) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 62126769446929))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))))) (.fork (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 101716973625493)) (.fork (leaf 134702322458773) (leaf 6936804533563976614036)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 66524816023577)) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))))) (.fork (.fork (.fork (leaf 105015911211163) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 1564735)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216607263) (leaf 105015911309487))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 35738222010417)) (.fork (leaf 35738222010401) (leaf 70922862567481))) (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 48933703852103) (.fork (leaf 57730333745223) (leaf 48933166964745))) (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 130305886871749) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192721)) (.fork (leaf 132505178579145) (leaf 132506252353741))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 133605092925651) (leaf 133604958691475))) (.fork (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 117112149942421))) (.fork (.fork (leaf 119311307415701) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 122609976533143))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352)))) (.fork (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056)) (.fork (leaf 52233044189259) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 120410684874907))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 9298154428528259072156) (.fork (leaf 1826911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))) (.fork (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 9445746397716005191888))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))))) (.fork (.fork (.fork (leaf 9445746396616225063072) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 125909316706469) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642341)) (.fork (leaf 66527500738633) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 132506789404901) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 131407546245323))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 110016382146554406048989228) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457)))) (.fork (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507057856721) (leaf 9445818464107210014928))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679251) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 8255332435) (leaf 7718330451))))) (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 140204310388959) (leaf 140203773386943))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3252619) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3375385) (leaf 3424537))))) (.fork (.fork (.fork (leaf 3522841) (.fork (leaf 3375389) (leaf 3391773))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3309867) (leaf 3359023))) (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3350935) (leaf 3375425))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3162439)))) (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3211615) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3539297) (leaf 3424613)) (.fork (leaf 3178857) (leaf 3178861))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3375473) (leaf 3408241))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3375481) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9663807495) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839)))) (.fork (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 647175)) (.fork (leaf 1105999) (leaf 1695879))))) (.fork (.fork (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 16107044871) (leaf 16107233392)))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10200743947))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 1138767) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 123154966773776))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 92369580261406))) (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 11274936360))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15034081376) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.upC 7 0 [6, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 15] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 31 0 [29, 27, 23] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 15] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [58, 54, 46] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 53 0 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464439814,43759407111,39464570888,43759538185,43759800330,327691245096973,362875617185806,433244361363471,327692318838800,362878838411281,433251877556242,332092513292308,340888606314517,340889143185431,464034445496344,464035519238169,94568470122522,367281180872731,376077273894940,499222576205853,376077810765854,393669996810271,499224186818592,19596021793,23354118178,27649085475,55572729893,57720213542,62015180839,53959954472,57720410153,62015377450,62015639595,62013018156,178140481753134,195734815412271,230921334984752,195732665831473,459649822396466,477244156055605,459649820430390,512430675628087,477242006474808,512426378563641,398961164933269543421546555,55572860988,58794086461,63089053758,55033827391,63089119296,63089512513,63086891074,34536232497912903700548,178141555494981,239718501879878,459650896138311,521224621297736,459650894303305,521223547293770,521227842523211,486039173369932,521223545458765,21745864783,25503961169,29798928467,21206896725,56109797463,59867893849,64162861147,55570829405,32174977212080062009438,208931102888031,490440443531360,477245765029985,472846644777058,490439904563299,543216462696548,208932176760933,208931637792870,490441517404263,486042931925096,490440978436201,481642737930346,34536448719079703908459,244119770468460,525629111111789,543221297156206,512434432610415,525628574109808,543222907768945,525628572143730,543220758188147,244120844341364,525630184984693,521231599505526,525629647851639,525629646016632,516831405510777,33021399163,31409672316,33021464701,31946543231,33020285056,26577834113,66311590018,67385331843,65774129284,65773604997,65772556422,67385397383,66311000200,66310475913,66309427338,67384742027,67384217740,67383169165,60941766798,56645750927,302267762492004626020765840,274910391472273,266113224183954,266113223659667,274909317206164,274909316681877,257312835670166,556419732115607,547622564827288,547622564303001,547622563254426,556418656276635,538822176313500,538822175264925,538817880297630,279308438048927,266113760596128,279307900129441,560817778692258,547623101763747,547623101239460,547623100190885,560817241297062,560817240772775,560817239724200,543220758712489,543216463745194,279309511921835,274910928015532,274910927491245,279308974002350,279308972953775,560818852565168,556420268658865,556420268134578,556420267086003,560818315169972,560818314645685,560818313597110,552017925607607,552013630640312,4107749085576597690,3723878398533908715133967536316,290175846595386507745562814,290175846307156131593326784,35421892403824187412675,295012731564574974149791941,2525699939344351588941450088653,309522645737434884140306638,295005647204103767823323345,218841991844292096164040918,251482546378130106297258200,25962752021863695240977312612389081,23909610725211147210972,2416152798,4026765536,6174249185,36780085475,38390698213,40538181863,44833149161,3490025707,4026896621,7248122095,11543089393,37853958387,38390829301,41612054775,45907022073,402469848453370,411265941475579,398071264547068,398071264022781,411266478346494,402469311058175,402469310533888,411265404080385,411265403556098,31289353326164871090435,33650536567599693697284,394124871286943072905269509,33945864629959086248198,191337842970887,200133935993096,472847183614217,468448598135050,508035851194635,516831944216844,503637265715469,516831405248782,25962752060549764190503219527389456,2525699939344351588937154498833,26714110299565811962132,37635807919851809476886,257527913381994995692802328,2079965361398734984301899256090,3179184782133857213496648732957,110876397855,20203726429766389912307142815322405,295012141304800008190693670,461828554846805744978694440,473913975381508598435877161,2476177510334555939557612818730,295012731600610359648588076,2060145022143449308805405741357,2139382855178826834701491671342,116241895727,116243075377,3793203039553154290014651683122,291385511383846930658562356,36750364204313750999350,461828554846805749273661752,295010370147117758516138298,19797493857452180284986300823703871,31288614639056880046401,102823137603,102286266694,113023684935,2436495720376259463441191375176,297423793991242605182685513,308311653576219430940381515,28042366043830084112717,229723062631056051436032334,102284431700,3773395991840173693419877044565,696981374102783336584288512231770890441046,110337495383,1862087914042038434918423728473,102285480283,3819501137640591709,696981373615926277934134157719443315626337,295004909280271238586569059,301050571450086497807700324,308304126367774272855937381,2525627403204806843238224007526,2198811231504886504404969623911,113022505320,27747218134252147839338,2535609513438380717716632736107,37783417958417406103917,309521760131528172886528366,3783299521305122794240196153711,170161387127468202615645079795671437685,470287788290532664729211255,105505984888,20771653705709708188292620749050235,3367337156862788469287586763132,67797605706495997883648211980384342400,309522645683378482124132737,2535602259293131225968621687170,27009186215327559356803,3723877189608053071708579172741,170161387157184808187556202357419348365,102823268750,461828407236833154376339856,3763492480381354750471275680147,309522645521242297663721880,10304702164991478401066422056653209,111948763546,301056475002715806500065693,309522645683343297752043934,10304702166201142054406405964435874,20771653702081897369456455469699497,102286004651,111950074284,3793203041324257920268678074798,309522645737421677652578735,3525797111177821447951515521456,37634727005355653271985,301050276302176920407773618,114095002035,284125610047548079492993461,3723878399419406515654096589238,1881880445346907620353327534519,101211345336,2079960525695456527984223687097,302259054529800367040696764,2535609513438380752900200042942,34536232493505190302144,297430878405763610013012417,309522645665335495506235845,2535609513438380695724521132487,2436495720376259463441191571912,302259202175839138057359818,309522645611292299977789900,308303240906033336071000525,37634654943360616010191,2535609513438380711117683921360,696981374102783336584288512231770889916882,37192960000856571285975,307100217846256132972483033,37193104116044647141854,3733781915305984538622387294687,101212262880,85080896432399607344424866670119424482,29856974740725743986936144111047140,2357267558304590876233798455781,308312391481982579375968742,2050233034920795848607724900840,2357267557714295065874019062249,3773395991840173693417729036782,3729391757939380719,30551177281039104840176,111946928625,2535602259293131199580342620658,115170382323,2436495720376259463445487063540,297423351269384840449135094,461828554846790351815905784,30992789678531565876414272769593849,30992789678531565930457468298039802,30830530399284500837729454481379835,30830520495764186554687255288386044,9278237153383517465091184522258914417194832383]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 20520022718208930188794401991656913105377718709502121716799437013952059472958003952133347889387552252785097556964651187418291985547373335396766246549309022186816950148164237034685563473022341566000391124494745267830620553940315570644889078431954699314549535315972536911957499912893195218080250343226984447112589339093952779285181613889352300948009938852862228361428820717654791127246549549566023513437758366835482715769089835007521567755427967600722835642078979916725618029295438152077808337251284846187125430490084758438287544390888029800039620359496015640018219415193890756664062441439775094476020049456320775843615234071230222708932836450167636631101466637228392521918477726308347438405082415659906480451950797064311816357648377806416122685699286975188721861514699601508977921205710611216374432805476818800292471293188959559049591838597023539805745128079600510924411448024276405465792736511989185146723429104158415956537543192049546441035743625537338914636200592686574975708891630507412968251730879355241058131368552732260900201689589899236760985287708454043440629221959196366516815377945772371513272760074713117294616684884778995136846848855683159055161528389001324749917414740264200915108736192887645171111502498105127641117470569757737297476412910155938103709101873472161187567854604111818248162758536438184681211748292533117306343298485341617819772085107320436542272999270495911656341754007953518510415680538135802643921761916196686038357127994234094024334813773331359466976096945613245684300504972632454286544459529268831421633204376300087789709348247439030003718120658374016474328948017546413528671796587763993507388083543820142557459368602426708870018498478341869338478561833547445928581456000785107669255813451044905084415741672917868164852788986792452461991000863961638767756774453641041378716395088867049433403404551036277969420527787946468635160899262418736353041701575572161950607289873275757772669262289640315012371694823211723109180795453454379449872924276927348355168237629681332553597343513575916283235572255452001588647575132748590710298672440464453423854118176624473781870099546170914179842540342177168495768378955093519539713878766320444327887906458746789341672977499033268830881362174151769208415701366473534835818461484385438647183054875207393142124191002419988180332100772562293981157764176049296384441671610571469167983759707211118116282153665832475507529002784046252011720987832111601286991411209884875447753802261979385433133207014330701179580140028355371665943241357455092713808878157970812213000421377153136998807760053703768763038969835297788490534078259237031386528147986960915964181000687836323031712322434151314598329139147111586664230530999648099465987022367654699331660297722911808481043198034538921251275749978563843540048462207578035034718324137599316446763183376640186273845727805533339465932367812194031567224765878863128207321977694689785209706896056946133457382165788787027891711352915835499120265289616041767636165358271306708512264308497250220843613374468570593501449528942822338496171343459255660712574461018994447751787437473102659332543177320836008550409304092758809650284274498255719832355309242134166188167195434525899862701946926759321216703349098499082545582477627970592194012674695909856764365199439387435819818974715125834039663417344188152085971826062442839333721898096594561797839862649268944845660017103233258868094195367157084562005068872290570572700153959398149064408477610026423695349043129975824655409325910846104978546147563188804676373187753638890050866476408556700418860766113918924914142951760221166226842542397005417159376024226619586217002809700095216576725569989928755347457323615223892526107908497257138156404299076464145578173341536046854798389602347737771442465191529226148614134368342470287551128936628856344948373433155522521427088679404315269322292776880398928544465298560667114005976920199358438882539659516962538155621466562536569215670611723586221528855846872359918960235215199113884728687216276880352117570743336817897670265806598829026206772746289321398341993334607941736407521119145876116227723880848052626702975065490276904327704628437106809473346450541523018294533893341316344664608825568730554312026833777836926022252978728077360144652536945909432322)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297423793991242607867564550,101210690055,479958604479581744309408265,70457359891139638563532955323616924172,110873776653,696982703574227489305465605738508566008334,308312981777792938081489423,461828407164757958756635156,302259497341767518455140885,3783299521304960605267365433879,2416735828444972180940004954648,114097164826,4209150892753042071183292895771,115168154140,253228318989209752806616308309103350307,696981374102783355927101626065835537732132,227305210955793596409877030,303466651661380148934578727,3723877189608053071699988222504,27585315141253940271372237661835818,276871759909884336914338348,3733781919733707576651456385581,3723878398533908688737902826032,257528946796050270118875697,3763492480676610742045980365363,102283252276,3773352469772257303686535320117,2436495720376259463445486866998,3367345621852282965716307153468,25962752021863695313052498836361790,102821302848,301050276356220114594730570,4288379048182891887775764714061,3763492480381408725488492253774,25962752089563983969367094224261841,213351479155282403686396023352931914457,25962752021863695313034906650448602,162184964378319173067663356096038966069,3763492480381408776077034001220,36749337333016075899719,305885979580639835958940489,114094019402,113020539723,86176994124,110873252685,295005647186089369313841998,302259497341767517918794575,2476107384224474260752938898256,305885979634683029876970322,276871759963934130317857619,2535602258997712979467032630100,2416716485041508486718147040085,309522350535497504375313238,305886274800611405442913111,2436488466673677744486849549144,2416686261748444168401519416154,116241765211,11419108681809525855385958064585358311030690656,36749283289818937463651,85080896313544063617944993504364598116,309522350535497500080345957,3451278015931227928228014525113691039389713046988617653618837044499304,34831632655246777521002,2466271563903663596975080739691,276877368242553078756578159,1267801733813660860311990473601,285340734711801393967174531,83086648750900355681845256572353123207,287123632921345234632269049637967238026,2436545287220325404174139560843,3723878399124258614864468775822,32470161148251430589328,2228553225847625515833628431250,30992789678531565876407676504609683,304682956502802060767794069,3783299521304906568672933286806,26043881735241000870702729293337501,30992789678531565930450872033055646,696981374102783361978372380764608531010464,116241961889,2436495720376259463439580763042,19959772940113096557003625862894500,2436495720228595412469614744485,23909826915584906826663,295011108088938300936131498,35420667275173707649964,36601258895891119215534,20284846164662158320711406885868465,23909718829193849738163,166172485690399667443894345174160053174,33059484033738884518840,257528946796050265823351741,4540129834176254911,23909772878986988360640,32321614270791040504770,256314707179050564649096132,25962752021863695313034906650055621,3793203041324257852086071235526,15416493386690639906371913330037706,2436488466673677744489534002123,37191554706249824998349,34240472037204135482319,102822351825,3793203037191682791817545257938,3773395996563116707419159270355,301058836672403184003355604,25962752021863695313034906650317781,37486702611429177889751,470287197922664710911759321,459410703171527897864082395,25962752021863695313052498836493276,10304702164986902995967419068748766,33060384698677232178144,252571493743627527547370546258772759522,51428123567027524616826639811838996724463966853063577258857443,28558900523671824005096054224491492,6277802213400281089371952912145332056588638753605576201189,51428246145719072950213014470044330724575658196685320746865638,51428246196610387731380196067278723795635932532915625851261927,51428246196610387552745564063524331754283326133461096795640808,51428246193615405322445211258395430610839483155431177031947241,51427902914614251363340938988661348941582352557867807905059818,6277847121326288359397058041334975851659577479108053865451,6277865080258407881532116928214200269345323011207141954540,6277790239317188031322755824370365325745381715299498103789,51427902869707785519728867754000330937080751654150300561740782,51427510547859457323561002463471298576167521201906672617821167,51427927416582145507370027681699208965163813253619227621757936,51427510505950166497857830273664086190192013310948522347893745,3451282952444850801097518233024870503754859952452669075758710386496498,421299188604413393664236511529818582788208297064095562863144244211,6277847119135150940660630195186525388498785367699454071796,51427927416576663716585839295674437082863632453349722385454071,51428123567027525731869346914859387254960888185105126769202169,3763492480381408751883483223035,30108185147923100734460,32173968282603196322813,33945143970446965806078,34535439789602838221823]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 820565924132603687556253365122614802471538929716065879319708996492096751237956719020389960596126506704268131685892724924106067827584469337533222831122965467682511710017188101624039762499094595866580020156289840331376941920475376083432072049614702640312427571116175232359496326810613724898146968638208975940171655828927452222799922913913203555405818869322553164820041398793786762521923836343563806474436074704369011865898652234662477933180443036041801481567458988444807470541660241738243944218375571121436811630471005220572106752669662324939092829989635312755531232520470921105416884364980385915038700415124084989426696801696465845606752893099626920723892268550590765150095554795059178622985174914159808615450532413860545865149584746807141656850864506561628020513601360730687348800170017214885790956608652392855653186022872877887169858582185755693015540986391612462951988162091970136678545879458532573043779191200264693219607358121527233353608771493727032181310543624083371673341781310419262850525788091187807034271883243965116041225286081767788589697918408315890888131121123686114451789652382702552746161931811600551833586430653815459223060742365028117037819740888871844653198425421048551665977087417706294171711379230798994997305527529958215241197732039635069013875744344612663877108792925179426180812775473435767828937886817460441010599424216936918661482793505900218786795483188186948396796379276581802574052884728102730265361161735260722663416124145478229677340346455915888355849789597672681544417306873600970615737816844069566517636029200299702566906572060121345448807863458891588472420923672510572041117555510159051121544981672126280504842291577155194820796763385824064126648877635462611405558001844999420150054926447060938037675778115539194208837565655031815022444657012439214824575970438829741156311903986328549959723399694747505096994727698755871281040720467970532418238145485407667631392218388666367720633467857819443647977873363220557188938619909534911914379227380597772673892965727261605562334743036720908048920542158329432468496810035235523104348773986213691842168199733723681187235210424012402528003095947084840056330556935904978750984909923659208258283274643795487697113345047685569522756682325966642542579195843484603727237468098068709935122080076812399538980511646944209126669003074546014541532596961699148401835300902114753799072226035398843356162692302611115574183867526269397051595208394937709017523644575984711236909330400343512242461506830892100829467456663121204794602261313002324554934603693881079561206229369298353549515972726392857631818808908859301118969775644419763694010406046355498784581755193906949034118020405146125150624688085735275750204794605516662526268016499166012277752740317366063028630233577009873387425732603303733059912326458102966428606903025242525083794881274596846059673791199687721881166679472281674778250164870858160094768063084674354648328065262059833374848569678668696616097251210290988062752875540723651350380569025025960153796100973069468879003522102233682838910184209787652887870938083476930977251038537223261006928040806474383209073306081901415791447192122251643236182063696975182255582060492510639370412012353234321765773597522380244886204653516069575389201339332935308825627906527972478409512848279676219845263753048535878846009678070711384884887968140993136114411428470246397124228833146402796400245604517467839936342734652036877213)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [31583672463447323907072,29517817253581004346369,309522645737445879256585218,31436639013189729227779,308303831273912288226481158,360275538129065881879254023,423142632912737698656752649,423138205676134613663028234,308303831273901293110203405,253902021312832249476518926,295005647186089374683272207,297422908529495076428682256,151133585431458815287268369,279289906697023172663088147,1257898213499540007081870234644,3763491271455481050856539722773,3783298311641415378067088446486,30911660032861337989466484223644695,35049271596843900279592537636475928,493257378863210619048629273,115168220186,113023030299,116242486300,475123491568991181428036638,489630601404366731524510752,109798986785,6277802213400281089371952912145332059097395947630075221026,6277802213400281089371952912145332057916804326912663917603,6277802213400281089371952912145332055850768990657194136612,6277802213400281089371952912145340521725707202623974577189,6277802213400281089371952912145332045815361903391452533798,6277802213400281089371952912145332057031360611374605440039,6277802213400281089371952912145350193132264119657372226600,6277802213400281089371952912145332045815361903391452402729,6277802213400281089371952912145332047881775550814667838506,51427755732175102684135038256294738492700450553397386882749483,51428099059071858264658289039409873373188924910048722629334062,6277802213400281089371952912145351402058083734286546932784,51427755732175102684135038256294560224499090144141688645096497,30255578934535570723890,34682797512225863111731,4863953572553266230,766316469351374152946378390081522901168749671099569209,766316469351374152945080296045341455860157098534802492,37783417951811477476414,1257898213499720155471990953024,2416677798529620899475105158210,51427657598577844857509104734194336016158360916301399571993667,51426627722661536243193709330975890648812880459910016276534343,24795342688717003560013,291385954105665107338073166,6277790239317188031322755824370378627176024433193300956242,1897368297227240889199449791139036205888759081328937958269107801706669098641822806,51427216203943845688647431434851304263828629257006520155935832,308303093296032159240262748,3819512132756706400,2476144861072528324441068770407,6277802208284311729420263229288166478318288978277011723368,26043881732822558899625518589285481,308312981777792936201655402,17201147286443001141712603029738603,28272707685934903221529326764301096337882566248077475453559751537920054380,249913038346299138246847887147439756399,302267467019816075650634865,99064255602,3723878398533872701730917553267,27156778182317086839928,421296577084850274418667390867707171097672941067111219488476796026,2525624985795799388758018593918,6277664516926457060935402868070607985593512260306958455938,308312391481982578569745539,3724005336778040008708385936516,3733781919438559667073521161350,264782796933714012697236616,308303831273901288814613641,34978161647371867460746,2416739461273467446775104443531,2436488466673677744489534297230,411048357058066173695497363,231611678321573300906772509334294328370125949920441188115030855518916497544343,696981374102783355927101626065837685740696,218840368692951995351569562,257527913490109977001727132,304684285551311819914482846,3763492480676610673863373526175,31583672470044662273186,2387020430027524740010880537763,10304702164988674459872449950356644,10304702164988673919436088834692261,307092543226093552830649513,279289906678997778231399596,37191933081186291553454,32173968282603196486831,34535493832798366831792,36306615475246240863410,37783490024808610927798,3723985993964926174641591162039,37783526057994817868985,19148892559436573398894741836928186,421299791132635168043165577680540075960810508421325587298544161980,3733781917667456045622029194429,51427731245174811469797212721330375693676338757720683492316351,4107742508908418240,85080896432399607344587011642351162563,51427510547859456163916804963389681570847979840504479274144964,3451269787805790464844752087133249947553966044092137655599220787156165,3451269786801184476947156828241520099639364357015176848902520426108102,3451287888155004747629825904616634567043602352068875162681887347872968,166172485690398457189837095243128575177,2238416850724183394544560215242,696982703249649489134168797521465664574669,5397357526731373475494443725714463767805498575,295012731672674566862410960,29856974723800044570495395249558737,2228558065830944903022669632723,421298786673733906700839322520582849202047154263561732380609647850,51426627722661536243128373122685165920564671163278657445598446,766338027080371385503986153071256190591822092955456753,2436495720228595419067758449908,168831266131175541692867213699493434619,297428959638095568348845314,696982703574217583366856150860193460917507,302259202175839141010314501,32322082735325394736391,3451261558474021521631136031755610004687869629442561753084824610837770,28042438110221288936716,227305653569584767202825486,20284756967689808503898857316717839,290166990302589735440487696,290167877673881098922628370,3451284597949432654198258897862554437450488735595653959087543605433622,207956493658659112690783511,168822178809387606603971444087015478553,25962752079892577412441265270199579,28272734691964135431825053281602999153578613750162321407067824372927337756,28272802101705035929489657755768161468399556395422217084118709372034389282,2812787173567432501524362302756,2694010198065413158121932854565,421296777952138736616593354852070220067796931719211950358599210278,34682725476627695342889,3451291179163898677754566760447489703995800042537901870948827983156524,285340734711810198651147565,259947093583189105867265327,2297859734160186512993977931056,461828554846816746537981234,30992789678531565876414268742538547,2357324384901914691888170341684,304684728399169195787818293,309518217960358043091506486,28272680742443281644104586405787310721642661051024565660771422572324492601,307098446706524521676903740,229723062631075845329589565,36602375944750834128194,34093618750726335108420,51428221706615114286513347311676102439931693684134187480552774,3892234614885201898028365321544,421299188604440318543481031596939469766869981504219281771014821195,4143813095423579468,273244834714925284021343565,421299188604392428057828972570115771551020925205369588650479621458,308303831273907890179970387,3423140386208716119,304682366206947704148235609,309521759915285021760066907,3763488853161210035830299432285,51427657673417324620345252991937010343457408635093684203722078,51428123599958080668810741864886060188795613729289321839498592,15416493386690639870343116580033892,309521759573011450078991717,17525824341162468728607610947966312,304676020545159103629890923,23204334450932379557535878146889069,74445774203715787254945616538280203630,23909772878988867474799,2387033729982806295956517426545,696982703330798934589699265315005591983474,35273309543754053522803,3763492480381408725489834431860,51427020044514614854873572201391709303192525409837854298641783,309522350535433719815771512,3723877189608053051911195858298,421299188334649276757036355127728757824626807462772786644846024059,20122012411110607173934224311489918,299849025120701881922098559,33059303711606328694145,2337458099824385562577063777666,3773352469772257303688146195843,19797493857452180447155474391045511,1852179558909884590149457941901,37634781048553328579982,291377836529332188116948370,51428221706615112234839341870369688521366096605338330138056085,28558900518836120726619945607927190,51426627722661536243128371128761953473093426578492485282993560,2337458098938887726866921723290,3763492480381156539303864472987,308303093296051953671116188,2416735833167915194939288622493,2535609513438380717724418381214,297423351251352848142472607,309521760131583148199024034,297423351269384836153546148,28272909954657347928665723753137699410724867553674453856489369767951373734,20771713134087214659384079620969898,37635789863667294770606,36306507388855183971760,297423794045288006176937393,2476149696628070683185024570803,51428123608921103630884369437672333742443794936417085100561852,165508358440621089359940225845609895358,244588336937372382973137612716209870271,421300393930582135521518552358857858963997510121758639253240059328,2228552017806835285576793920962,3451282953449383271106019321998569155915634651913513089442321838020037,51428123608934622565652950088411584367161529297070264029189575,2228552017807249618943145874888,2476144861367676229619079419337,272040631477986096472167885,25680714304861597832655,51428123576005894550359709164093912322439135651957361886533073,2436525943521749829172438275538,35049241881443712377145271124760019,2337458099824475636768634410452,2377054043947056028433671001558,51428246193615405456249682449579169460053792791321346067830231,2228552016921805903403476587993,170161387176995477069626962895728023005,28272653800597164623995064315391470665787180741308692722559664897815123423,295005647204103770776638944,421292960346241178124106414785871140490428161533003996139547956706,74445774203715786664649797383481398756,36749301299813494134246,284125314881608709078586855,257528356446190115056555496,33797732162838648165869,272040779520321841877620207,3723878398533872664338930374129,3367337155682124784364033807859,2436545286334863663240038782452,421297581543715605473946061175073803726287173602083632845469685237,231610794790189603500482075868376165499919240943012389199318085457231624443386,24501794604991983818438259325310460,28272842526813486525545668589458919704261154537922257022852930445478106621,281709381649664939238495743]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1483300116246116119569053474806111761131669856306855812469076072940371141121249398659956488102755263609192970453499564396931879112168942339472342308897132787708326664239135893088397161229668904157849214058470581781949082692285534565811101853477002555521717282058560383239807162336283331229339614534754517937084009156640286187621694455367780808702917120150507684473401864648291627864072378680120137602548911000675105398757219312234390905457464039844611800313899626543748715202728553538403864897031989191888453192731399701685279211915852165907370482137357904810462392704263587184434427123182950832984714027973708981137237627907788682124035106428574114463975427085990250867028346242705927293213285015573022757372833881064613136916942531210139196830300485376320195531832268910590661970337468227305176735374165545957056971223352456971318180887645174546668870675121884409501589445137586673918792348374202882155124696480832869372306749335064171047361915136903501554556311245381112610510052428845007264039590548887803391708093719367331859135536183303300959508114221486638569960748050294841504951153821589703549653106107402236524060455312869513662329772121440413494474791761379812740964792207032489176573704247010189587442651539949036924670801139602792807930039828677787006695218771973294778477282721139295254217746176164036382832929923224701485192583090210393623537867836013317602636929056442906373539538606045593322421232692214085538805515371757217781188580500623919260422480022193865691386551956026082273947465646183667966437630307560468847446446625440783169052061276061169419211723671111532856881438769666424830094405455829450142084646230427705305297583186747768049884698482134383154580930380057459632526612132647624352466917067479555559876073881051713012963423900426957260386505363127050537900829492957727718993317431053008493424269705677013911247536291404496038401044855359904708718845308895353286092055986894737130405595327440644751848474940175670243398823108936525309004603215016675608160784717301539732230430405885898971843769937617355236071567228217248915914953633393266206316776898530335370312731014613585107664368804979938398182828671013001495193405260861502028040069545777113616044127179250737990645293076562052058463837620018845403276932691139302769739340475072934684387820126970534396601739128203014717615241023571929874346594351371305524250880583999955516819498024245748482165740112257573619490629162936271144442000575452536778651533943820221411587796125061220243632534160695664955701496416886565502116976952793019299238017967731738403090823716946041752498020773189375941477388170175348243250480357710026128344747023011795483238717202233039301706091192926377449669375784470111038873602434783411850339430904974983477156895905615384323026973353355365173611836804087808858880197719818225370540884532976617668762201420099378219493242974269673674238556998615609307028622048474947501139020906121282196336621856111806703686449957335933701353199916317968779845391104975859068494643542388300825233972296132890233649748915415070055462755102931652897554420297753358227218857116999703060768837760515850827519841714272564911310989727498708950346431419342580281262154766252200989875721040693509838120774889304365799425637868863683716190859681702317048310773945393581996529856371566773789540983564251973501553522210362607483279202446496212238184565768203343626134494592034483227962956902129126593323741651042090770417203459248427158907654259409003422063453594339329934246140845555488003873825040689280209492537504051264363628352006360312775181214087177284737240570488415472680161283572938908886385958399202049268201135064270187658443792202373502650949243197553169211562103858623349602468124023936854039147387517155014968697444375530078946240169957191219857838995385392452600398309358029566746111224776052251890257260232307036282784113830802616261964391421728571404028568658670588433980309092365065414317101097550178)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [256314707251099346485908994,223678285760603619496564228,243021246520722781740602888,10385831803404314033131170755810838,276871759855834540557342231,20447125209836485198282560304485920,33797822254624552359458,273244834714931881091110435,20284826335851861729320266833139236,37634654943364911502885,36602663981589582616103,227305210955804590183978536,32616690140372225660458,5709682301696517132684382637595283649372755504,37192960029470452225586,6277820180004570578200722650568488724374497152266423670326,33945143977044304172613,170161873984468820345710939664747959900,37634745028553745438321,766340951867705663192353561239460712334833214938846869,2535592586410618522293267371670,4017553956854798025,93547479192922694747143355903482540803574987658963,37488324131594596030167,307104349916928658944431833,4594082886394812122,3927605124642084571,6277799224630012567050646981811529082383413798288474674909,51427927428550746631237926904517266531387920626033677717903070,290175846667452898950387423,6277664516926457060928756241284145977339963043257003185890,37783417916627104863971,37783417958408547636964,31436639006588096059111,309522349994931395518699240,51426627722661536243128371128031737209760395028019388271728361,37634745028553745962730,2466253430016441439530350188269,421298585929104971707521162777037785560079987810973176440835446510,308303831273890294772242159,295004614078322860752017136,264782501767774642820323057,272039746358481350119560946,51428074545133533532817300112375697425275217371184215337375475,766340220849278055358445832239862315658001940587910903,309522645611327484350404345,308312390563164690628417274,259946208121428378947196669,279289021235282238562309886,291384329711228145885452033,264782796915679820830971650,1881896165367509754192568358659,2436495720228649453464509323012,421300192769030595561198210640576693464673468009390014635531212549,1881896165367509749794790807302,2535609513437822187798076266247,3783298311641415384663353431817,2990941722028486155076035450634,10304702164991478743359784409110284,3451269787805692430040620528410900585003129594320956115803716683994893,20608176124192823071773857920718606,3451254973442783403821360645237708828325520147830145932347458827753231,9087618921352024811390322480584464,231612340970097495686074319178374022486851326947786570439849713840693177128721,124232813523199499542396869181042300533244967458579,309522350517454505678575380,37045548195469024040727,305886274800611405442389785,276871612173775768615229211,19797493857452180447151076344534818,20527680415060857978788814892832547,3169350170737839209475057129252,3451282950033879698520281881380023248132439943682993647424693987088168,2535609513881102575485661976494,37488324114002409985971,461847149182795861154797493,51427633159473885881626231375382405100260075014697837367564214,307104350925728376260302776,10304702164991035156725125017769913,51427534963016345793529978611258412096252190076578992787036091,421299992196062091307889911246653402520195977295215302942120646588,299839283726515924628969406,35420883443539787683779,421296577084850274418667390867707171127394382342336877748628133829,296213834703536110908839879,2535607095586795531661597349832,1822466577016127052733388953545,6277799219878838797056521232382832943622553064043782772682,3451230285651850412980524546566251643053861693522858104912106014808012,6277739346175842229354146950076976865184893706848489609166,308311653576219420471171024,309522645611314299606603729,2535609513438380704520614156242,285340734711847580704872403,36602663981590121453525,28272788598688209720493251595862417345204363721560355628951095553114937304,309522645611292308568741849,3724005349912247896576760616922,10304702164988674333771660383983579,3733781917667456036819493722076,309522645737445878182713310,305885979580635433348995039,295005647258153567937763296,37634727007558166058977,25962752096817538851017276697384930,309522645737434879845341155,15254194488524990819308924599703526,51428221667694592881898731707146479390755750216475416938321896,124297666122463434249413908153408690153,210377887631196877067917291,22433835080338885351405,421286934304043304904242866840684535625974463901427770805644597231,307103760629918017554520049,37486918810581583501300,290167877601823504884570101,23319422911065019684855,163512407106055497606972960848680130552,290175847388020042164213754,308312981777786339131889659,309522645665377289028507644,421299188653489155317249236131936018204041477594787286231966193663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4502585432980149825027141598822600840753172447669636938782054233091987645160482142236841560922467219279661536108464277882849900127712514331371811256294262197343220774327567656862132827954432858662785710974370759764264456725002146357109044664395656820621939865509284199126072570286701302386138485927708299334140409496875991021682696374855759434718388497539354313093532937858275543065304471831480632364940483854994978992072079503915141608386414143176857646365128832601976670433037403298878618484268200582034910186302053616074346206502060197809276098849325797311836432217118984586089463734708543593020241193031358986896175578269707665818275891625231268304727066193026779960013394827488680867992176340314441046671029841881400404707269533663926495873879890528241101738603511642887726519974729264597622494673964998748456817405038491594166427278284556924779182943850355130810336601824706956763621940759832035599160976602473063582427985919805303147250399322020218924617807046291472703229161152114670338432556958532699537986316527997585018869743546685128300934144879221282893830510248766381624540627259239674033551160564610928214276568931500349313743897072156909003361183450966032191179937271747422384979371637154728586661713864955805184876539936779753928558408994841069787907529506281950447395855094766825532605142463851959245584439349778515466248103864185979797311552808536235696380124433772143346861567479238948471826832202421975430592290269592703346888233032318488180349300750882090378579073475863359762497926042242896420036355296700750429389517615623802804058935080104170898254443233212951904261867242405227341782388830797904615690364673162133137723000988139998187400393433063164691944146285872246688846361786551374328764938290188498748038639363544380466175718863642857904495947263983182352324704174740606749263538322185169143077414921365187176485949438598168804370611802621696051485591995929551515338399308935517057458980474914659803487857539070019445191546383087453296676064569511839239075581167037622348239096155002890285872751745988223095811114879066759392403732759642037972153273659457223455605789524134673471611222763679803113204837942354772148376915684488324587896812151415698515415628478663453563431129912774678117623108767807634303781916249170175141266455223547139675191116403597100740359126731348391261739490121126060202926764565491313236618794428397532950707962644875270669812691264632223013468584542179030961704716880765860948762611806707903766753231404239337394618198399246661239991901673674724528357819038250619497358842875172033509982100844496034662529550545678737662922819667869731627862031665288575966045137505502771023426419666919574206680782455692761699363536050887720813800196936476784365872475767885964652378242394842895444097743431725526743668447498815765303001012945842420406902193314952912664942900802089762411851457494745637810608502680252636672389773935916878362899405711780114336318043517473154370971618477060183151393113391917341690094035835531353771981956131642507904301728070302073604274884864659442163855069955343928358718162312542883428608707319140177973754787067292341982268661829004027475102382971315059544771237383614720925214414101049065302625097109317004631450597286451698941064829426501598057337921259725773725355659598248389582072421648417229150430879493986124767671397247537441793387296687210500411812304013892095273722035751541908071679400742910)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535609513438380717723344640000,20203538195174373953535224608856065,3451292827882920550794293774977279880805595401434952518547022172559365,85080896283817784868445319669868369927,3496097430124663032834954893320,20771713132869729046109493878724623,74445774203719413442108641271005517840,276871759909884336914470932,301050276356224514788038679,2238421687165529787589800859674,51428270716539039622907681914708064290290518206500722868918437,296214573077765996479420584,15543174385595347626160881181440575115430629718660217359819640411014451016768290724012,227305210955813391914637485,30830500685095895032000235791358126,3763488853161210035821708482735,4278471909355921905637561997489,28272869478532028385874591607643197375196500759127617661956148136357304498,2535602259293131190792571590835,51428123599955156505891882558968144754952686424304214485145782,421299188236557580385776596848147369156782310658438521792651761847,51428123576006990765796135311975311832208317881149436678019260,51428221679674157765740969290258986645047887533590729246808254,51427829324890888388321478558458356612381162825217339152046271,305885979634683029877070016,163513705180270131314024237252435712193,10973219025011673613057445697631738572217096386,302259202175839142352951491,51426627722661536243188266806947238459389248788888558941149381,421299991435833556290338645555536132680406613123030250126423529672,307093872184388361979369674,299838398426794626219514060,17039772999334722879350224727990971728993458381,28272411100193290682011046315686091243049058595904040497571046697419806930,3451291179967637466990836072944566820130315635954861108785322115635416,2436495720228649482054496196825,284124281611710407660214491,1350402613011954167763103355039852359063775,78143640066610328605288831504589222410526794123602989547428066,78947109088739823743059812550759803711787895620494385965078755,78947109088739823743059812552301425316124633543514181124135140,3451182565818722753768978577460453225459191700742750777366655500458213,28272087579186976798875470313902076290113040608231238762187534993803385062,1531978380366620149370905569400339313208805687130775401807682939520852070670335665880535603434,20642754287578719126575849649535331338367371303887110123440777616195312658586307598571,165508845783010271029999256279255357677,231604941448699713936387915671036605980073266332665884275794826765368431941871,56377825827973983312112,270825063749467273217153265,3723877189607782855722345994482,3451258259229324870489354229432777300749056138296038918740357409151219,295005647258153567938287860,218841106670827722264287478,1377627860821620814672657109097853815625978,309522350283161771670411516,227304768017763045266856189,308303093241988962637879550,2337458099824367543779434043648,19959772942531243344146863953221890,308312980876996044913449222,25962752096824622490822376517245200,2337478651710892959462247143713,84415795567515961177601501204367513891,12583341689399616483683880638686482196003667268125724805144757301787873222330156061631461049178415,5709682301696517112872505862614483629014391089,297423351251339651318585650,2416686261453242200233012402498,19878583880573357099700322149079368,16771467225133197514448714647082685405922597199,15543204024751136857610917376129090148389795747040399791850078388851825553894055778642,2416686261453242209030447602003,421299188604287667620465088003091589302496249735483137274063788377,85080896283817785163665322033730820442,19960198792695831695346800077248859,156864157588156575024155727020209412445,2466271563903627561578576091486,309522645683327902709422432,84415876746691316183847136778507491685,2129479336930903436314551294311,1897355630921233231875949165513737547775338425793896363068337320853669698899712362,51428270743479264590029120160993450423654465141846455884880239,299847252377682208361978224,421300392434695875954130883484133642925735452866539782346418067826,257528946742000473761552755,231604941448699713936387909682899557682035650732049231422467730575598293293428,22068687852423998955517712561215861,2416677798529620899475105618296,3451182565818747279693080378234089455953135737411579140184886672791932,2456330566888990515666221799809,31436566948994058131844,696981374102753636903678039636835883817349,252580904543996712395385896879654738313,229723505226832825865705866,37635645818847963879820,2337458098201018016699395512717,37193103907133142899090,33059303885337755949461,1339510918976751834258483994664967983077784,3763492480381408787072150280601,11062411080211254139453978545289241812091935134,43403303839772758020994036498304324652835452822560237275000439248276855203,766340951867705663192272411767409109055531185704180141,304685907621590061551491503,6277865077700244792871760373673665795654020537494809778613,421286934304043304904287528223436874436949811339717180563055876534,51426627722661536243199161160330898001785543855131806210628024,1881896165367383631412501223866,28272087579186976798875470313634494572979131854098912143990072545144379836,421299388147461066009861223552409414638936357843476406355908008381,231605162318069367189497684630374807884810157622752203802347933580314368973246,3451185857028802737423500035280402362406638295801566993558618367760832,231609800857817719885141059862863473552468240092849671823860037917449038764482,28272734687026617031187083285380051442006026058811586470809002502924442051,421290349071919257264908718991156159519633590539898804742829021636,3451261559077628686128856055935317398095082178217496129701339951176136,36749301304219057396169,307093872184388356607842762,15416453767772203485967539201743310,1897354726295037261900202600929483689568322952561017689281799769506082166045317616,1897354726295037261900202600929483689568322952561017580285047282755305415830837745,231612009551405642881850542370868897942439492608788612779369204380944101710335]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 869738326669405791369453582497383675102183905843129549343098833159002741035673383123025763921761550831332486955295344602726285391057822969797550098777810841299084709968059120446681075478727928218612853648885212272937859204598386021325980102090505994171838031320279077255393141256400205438483292161169245246483702798875367377162784286320744061076250635482524901160967750876506861281771747086893671384174533871989599611392591747658710242232146911696133889168058813434126223949361169772503185022793093081264499250647418710883124350620975517857294057616876877794040617186418207739361506151509463449766849727269014837997190742573333570422192369849185822801713180973427308299558868536388071763950228201536829132360462347014174815899043626705927811635268348282610157918325009209111251411592975316335677350515326440646833125286447729044940062426813930486368614469838384138830521873678447932043602512113158376720629336436193885119321786978344041565404834264949392479186884023491965504627699664820002721794290329287510907489772161555167946307195991946512863945752136495412001360869268436608220181044584190266382521757747204535281149601199535634015645059513317430716474976474432182565010271168086936752518671668114538766790975164406922614812706579062891958586749239053734437693920812747337227152704411375793280396123424050490455548359582843125823135693060508631003968190562443309810373703868579145840562727105960856320076563099129321730035674835977469790180932741884195551732018167437318929209869766904095455971570239568759325813410479140399145118059159042272155300125249901840870789059573751463002954762797443914211106922837201311319142709702490983162860655575862382399544250223099878179242263068653453044467282896294903954302922247082204683797900319150042680086176072895199309484291294957953992054372248315881256463935956520507845834122150508334422494526143485129074423436718249738389811221427446662997833190083745953677348277982385215233889601604496463005700938219222513235430515812963773596611208563294427399538543513519334331110087660364760015599091262439884646042389953348139584884468772437450526945074849283284542692509172547802203737768062335964249635303432723844277860339322453782890997037103816294752884090398610150674717531694853460288480842562406629198960887102641158785393444052747502217599583553299407702238922901675769267900288294668705830772164720022301138800821604226974242894229486100816821464038610425635622032156891186163159316815981683555021116628628013872261101066006874827315031646054249465114429578748415184132371406897862232066036270277260145645650616391311840791707636994769223132525786030550480980980805553666967674334046946183512443331027142853234271611013683555915988771082500507930060975897068217154574489611378039520864752114084660301287337737256946712050048708775364775547174236114220450867060736401358668961925805279679570018073996597371033101810706927901064740581405755134888111214398739746765188097103739532619157572176508565434835261445768895039582215347346838527366853973897582612122355644032064295625858473643557677280741260367110874582193138656594418332241210249735803413466157077793177317015264526951936174517244827076318362186542009075142710763532433211934887158423809186131295101091103784636186092914626711021870262548572041008835673935514697748577802221304289214924691312099714551631306261993515181910079047542)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5709682307680071622097304717422663407875562224,252571818856393613757007678943158770418,28272114540779952049499229080856299790626239944183618626973260808161499898,20122260003954167528436735651093266,28558900523671824005078462306884390,3451182565818722753775558055829733244809946191361691293427312593115952,10304672454430092307594128318241611,301050276284162521898294094,31436548934595548847048,6277820178908444350202545461935522469059294054889462602728,85080734143368687593267697174912048106,299844891680750355571579884,2456268906358843221427883908078,231611346997236324321326794449527592401258785571536947210477913540900674247666,3451279661435736080855721676466858570861832183228683826336775403379703,295005647186089372263685113,1897355630258166779141286140300410372255898647938670888351449503273734127708183547,742388764589599545284642051138086905748476155372805117,297423351251317657861659647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 681837868004585588095361207224355353001470502617953400606443602807554862587969465880314727379672668438389742221803976512248258173080167678305500145739403363688537875538093995829842113915103590485601772972513634288680158949079707024440691723840663663261807207468145761292208445308112771721948879712831818708865216319918905585116868314779884638705349082970142978280293031764140184908398242595771571493731322051012368935803000446300751644222900858963139227384354982041491040363776194089943638904679897874239412707959182313521615171461519200477161327069609509030623617098836093811880599285447525477113804296323146117310801459335196838093653270930408552538625046313563253729767768206426630849864331157066339163043413720488662128196744893592326757604607044347826496800260930538584471735038154376347257094620914176253143276616264842454105102065020613858989953751752868592509361472363387084797079766897640552832678787529564868814862581372886911205642792990634509420979315650945074875375139635036423876156930822439506400042657837691511231317701531996733115847695922221977660508216326338277482000512808546347820868958232380666759479327395286051487919993577030261769495208430039708845470813300830527888628635965050649764591987827398019805394967770220565246848154494485035662155869014123947202581560886593112943104721056690489932770238169727556338293991053248829310616768773636472310503231962825535151895321363882530724296836201217650813640253471483006361343944489731748163570202031526072123694056886574031948724248781694879642454667306241246337310797129575524103538798003270810186185522278484089264030574932395298579343072122055412615049907436551337776126875193298309733655064890727405269117224664076538656031802650659239387451362980077518332311943431401695831804079772745771927472959105437471170201995399267047189474170097807412904082130544885861686444975032337612160112676724502549019917854915860755377397376964891234291765715895353770338155921946590057071222450405852301343104177357025142318331214141079685032574613419768478157607603413162737822550633769126218855650246344796927602244683727278487293424041389332202150717758960303226229048183149887468968230532085206942913082098384643719888688558740156631604279915946366238388451688104427600414752965745642094964530721342022485152214546381137600406400508084515990812883363336797939258490834186071420372490002036516949757545744830344479922324620424716407593884325180837298423868224199876912618650887176894791242781800483581031923971812557906553413879153855082431727371535246484324946474174054611049556518771473930360586809332379121094153943682330425677908727218390402266540496148309132840051648750920102231590326468764723024624988613822616909367213436572519531892503307438995097998268909624374635180383923706980344723251941752327076238331579629405363629651049622498579713253808139880659822892276285730970767319173871849789901220747261053117301042511582146997399442392376042480)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080734143368687593267697176254225422,6277847119135150940660630276336001070126150470589093944441,766338757385175146984913941558639810645467580441992329,15254224201504966097470271701949742,3486222926243858164775181655489,257528946778035870267383235,15542744517408752079395960882301130070539523986016091366843560723091991003556454014412,257528356446190115055902157,51428074545118553096411388559042939940005652093698869899992545,3451251684643527334332139548533762827335694463020403707333292313189859,297423793973223808626892262,51427804682231538189969048351107194741574117966804028524240367,297422760919513692418055664,696982703330828660862397584313145031958005,127326163086612497034411716487337930704212558798195702196537244571686962667512619334540790,1307904422969826679881376543675308117325746921293310708291013141078897838156119638865481735679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 33322322274087633396970982492461225988059692829787197047600461778391390880542167180351569301138740396142372295472482768866297008170714145798911545046141797242429683087446312127635453282110479062697516770496032662710582039300041378496913869090896063813113476318498908430809663954112638010184331772271146304384100127899482126222826020165155892793135180669122369011629005046324193416731931851654762907550890346825683602247941279600851175351674561648162124194307761211140403091545984917473913254758150763915451716395764135255119154771135831706974147667977387477309959575462848535174766545376125251996455568569660808211445427633868095479543503297906008531449040796468308710491662836795407812908558241277883970516554353573869135224959930366246358980125639017767048280380153127252258801899930245236323010639763660887965693326483372880183201718382972336677405733216403356347445646468937990717025980318405821852168571526013507012651737430012815253882990654080766518339704355936712940692779844709755392976261501490573123129925936798758633086595961620765384032758573916214037182404878159374997594627859905934544484403896671810388623516856487053127667267527350484441405032125610699553711142612817569120452511479784508551568803725904219073804926645707142356110592042755494409724096294549631301560753799360805593309268538904168690306474555156003144255097589930915074116181629366916052335148845926483378364300765158578285713952008929321378264410897272033548486468531882788465550962386607133413665042547457678865410799988970899174355522828956752254897948354265999720707662175957874956198927816269965673199498630081242475991613749295094748117383921873901090841818268606317080333264521785126418543939009087498097879385387448563039600613112042955404101434059819189390633356003126373753300414115471963771725615442179888085806408123062344500959382817936208859583179503266487682484655193770998843702853984840076717811833073164174578574480689583433072441682604526497426165303581877187873742258260872891372790971852023981094940123973384680993698480078616841579115803686499383428514938249680972441493269577477290282848773018306741176720925303787439095306931887655519619792963277374361488752016944453369943453922921697946800235121929249601989455289796172469706619037572434561437550482753007018635138854989168030307796053286641680338837571711946279677895881593690791929901566345739671974246378933091057435266472418631795699262900719009659960233377765239589754401731797295859691591180064667615938483072787110523266904346561391350352591411584740291839499472768574170600144384742736832310064340829336011807580546415906474312881213153722095334125362636911788445985995866270627557469376523547115046758026422326368947831819931451831422059638636171491188592238820545714724799355568010214397699260877418572838205154344491651682182179115982196575400306679212879537084136556441267456241384568835928551040269600052056743401737148924129892988770571082479051409640929110668802490326069751560157786685960)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1897307680347748056566889829744963805440255365006065134378521498760257369818439170,37783526016212301487638,93547211594870013059671971689812988317788676202007,18256347675284002096995674394074649,20609027887392046307192482953076251,2535607088944868703243995618844,2535607094257530996472346484253,2535607092486643565396229529118,2535607093372087280934288006687,33207976850400554950177,31731696813386354171426,305885979562621037255630371,309522350517430324744298020,305885979580635435764915749,27747164064665387048486,309522645052762382226628135,20771713132869729046107291097374248,259946060457416992473521705,295004613916182279050862122,425564321925098646422986284,1257898213499882300444222692909,421295773125339770974242575756612312794932728554828689121137827374,6277865077702519474328522291112267279744459401896366349871,3169280050826692272139925954096,20203696703488673520364641367891506,83086648671663730686843616574586756659,1897360154491619510868989659917787595980929611633632804443607842869853047126662708,1536052452319289121543442460777158471191809013947272604621048138519096752431098504968644271669,766338759660052605061112084373355148720190957988781622,51426627722661536243204603019339963541108310750834574136090170,51427535001927730939654125243724636629581061710683812087635516,249914336579042636073343527835762695742,421299188604440332062415794732406913107044923592713861011776380482,309522645665370678268042821,2535573241088459290209806163531,286550102550648480237821532,2476177510334555939558418128477,37488252056408374025823,3179097725453571856390997417577,2476107384224384177762053463835,309522350427358332196888432,276871759891869938404859761,20203538195174373953383476971708275,51428221703615014748808330905027054673964019017650833019805556,168827209659172840849584784583012851574,696982703249649508479343382827343434719098,93544490887618915154577303509108532424741567242171,6277811192866340850439482355584962401975136885706916274108,28272788620083786310779577619565871623680773192842227389672090758735110077,295005647204103772118818750,299839283870510164278190016,222469359995307095705198529,33797804220431612354500,3451274722511117636364333340611542950339511592352432685442144807067589,290167877674017455007473610,252573928226992393530623672071119347661,273244834823031467629715409,766316469351374152945161425694624884005967367276240863,1822459324789465032247671529441,28272802062203283821983662407355202309980692487502738874692826024297537507,28272802062203283821983662407355202309980854677430744567777530420610899940,257528946796050267701944294,93547211583980312379665661105625224587045703163884,301050276302181319259103215,165507384894864844945265952432606912498,257528356446190116398079987,127330230986891711194226898728349356798658730072682560077364499972845255650287333468446714,6277787236661494288380970648451285872847009061274607591420,3451292815226787658783359382903018711907605855752030247506437609529343]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 208374698812936732292693966425235619693640146968856645965441103523696981418246862126362198758549886481961769059318687862660625164031700240290624897908541389494221802032587944907811086474834776439543505218859673003427670126203750170987132461908790542883677853659590413017777461100006810733011853731779957132106214212116425611622538379269776558214401886947308699545243865771251697872039294444473419691996062597092093093008926557610803767117736276675917672769249953792988367523795536990812754320365199028373397619337513682064450587755372657253000272850976671643113060039594140710989272467287211398083239406534284576861734684675537056358796351334891551658188499922259578757788666517686277614381182348968122936279307863239418744980502412486428453594832885933073752175370022962917683687949316525416893875893208647519314448315457210069304638170715468259722150516928025074110493197203870370584238356161497084002620385904507392885905618170809799525367357193952279171046891454390654600482365848838142924965688878473743733093890035046337226992058716898629175177799472783633644987424160395617600006267132410065752250118857260573543393966754152325247363322666813018541335176448236114124555269824236204627697576950071271970318873299747466469870972358005489196453170352545234705696533146750754012627010520307917416733436084084496937947539433334088813120213365857325575933234292792887966023287747316325605844397896268624686332816026072285175780776952010378267382315319565905548928236586398415771586994906508105113315997073769278357787580541586645658706652686063252730962342827177781197014876711108939078166611846756484228160679281518516951996149351105799455130986555250342796703872539016041005958488396895826722525374387478271183987966994377184778172059553065502331150260043468088487857557597417226918934795766842085575427330956078221850904163249201503465335744131369500598031248820738417917262935909862461414648594569446852687768107667914175404496924549267131712646458873094367812149203529818449866802113902583775505309810778894297229000178441762051315829765191598612080602469980752440039681323920232919070875744186590934306758720156410691988212821608808016799519645239178989079369299793130725628657382323247189789732700740958893993824397455794546523057258373412347627939863162722974652517768353650159046448322904022701733848167146952943581358537952147483699597800282933768637386413972563273340851794555561300048465565369548425492010337279270739949260558635080088718193270488243203144005152968507075653412096827708052009184460202696166859755339928119597025275673166526717712977455227684846214538318498386057888788166288705341674223846780717770637240260933668198565170596384877578410515575417163459259216248580954392106690930134443456464088956804476379850430701148737425578395993809411663286632575557097689578898078601630151310372009043469201309640599801158972095401731050316996478770238695209964342498998070511073138326615217836287470936440352405338813679921475678282053424709275237709597768862981907790593295081164694952549653721439897442699673449829848336153747892449590967900619847376757938500468360674614296241840465250121278512918565197828493861820974871917865434410824871642472244440160314124020567321257575133422597807017769)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51426627722661536243182824948262671663057059873182892096921601,93544490887618915154438650584501737189216711778310,51428123447290714555190599755762835937012077528696967379460107,421300394028676815913701707739674474434304312611479219822230675468,1897368297558592131812212512529443509383414948447490409618844226977016158048133142,295005647258153567938289687,20527660606810860853213215841329176,309522645683363088960823323,309522350517465499452088348,51426627722661536243128371128031766917893598404782051436273693,37634672962157171810335,290168910637725959495098402,2505862679259589916954194649124,93547390000831601304657103975559169504680724045864,297423793973223811311673397,51427755753133402653912225932085342197920857590249749073535030,297423793991242609478180919,425574947808184233476792383,23319422840687685443649,31731822944967077961795,20689919883639926606610182146629700,51428270698572435244210425174276914207822507723218456190820421,85080734143383199721626390246577938507,186110094013833078342154258689424597072,6277865078067448868757277327050885721954797887550995210424,3179181154470504221527139688636,20447125209835894902472200525095135,11151712103540825691087999020226725076443996389,31140950614475461435622,299844891680778949317239074,766340951912530379486972329962265879119596075053130020,309522645521136743473455397,3179143669062061910571241382183,15543241087264845935925197925305078741637709445355906406908401058783384577124858765611,11151712103540825691087999020226740471217398069,231611788776489606768712860149952647130255958435062939583284283342301046939971,20609394359964490974278384042877252,19472975300166533287449279930704199,3723878399419406447471489753416,301050276248127125394170191,4288337944261762636881930428752,37783526022810445783378,51428221658717685921857623537320088677943414950634481548960096,83086648750900355681845256570205643133,421295169886052034235735339437568340582893139436895346725896495487,51428270635705941600792342618276365898695536953489019361993104,766340951198683307236353717537053596531070519795950008,37783417923224175550906,51428221688653258762303136873401599317548607152678925891445186,231609027673464469352511218938220044906712115100373742004845432264122293985736,766316469351374152946459658369210396666423087375229385,766338758946227310881976412009804522106541035897135597,3451287885743469638797949908830230374548898532141907602403314405122550,421298182894885020207966641932666335374196777371766266001158480375,51428000916490018408916782147067063995195384432713128521671163,6277859089929686908753707472018088305453669405568606839292,62850993700491828869598923839339034394247579017727]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 282406101678624189169252350215309256438562132207752663363486435487097637164552229950595655578940372065832852513966177030789727452063528656062073965201888704759202615093907900142058732636783185841124560761115888633001386720823147519025771254085588571583409707858564727296946124403064222073916029429329552274838231906115960240028513524019413788518520898307280046153760646881020093648625334644697994045937708896206435199564722687903075129475948900432981997879340317684473383873186369527348477005395774780199886494301218002977312974858983099039965589457320610434406384218651771703991489245997197192023865506934106435816510308931003988142813055607967693012928123657990898505171311254332812740629564724764588323161481311372603741697030635931324543009447549897934107286678409460386051203590995525701459834045551211949367108658953169243203258974615744669094716680256076549812011536495185017463870039849990298425447578802552306841384588279099055519427769826745261933777818349222338642629704094740230892007743386079054117255567315277625846500760280100732323773050845004264201756440371638580550428579201176122665360143612853914604419733816718695098247579098108317917132943098508255274284196055507851471717853801312836023634736839605782302493311979946484833485418702043219448688031615134804471308409803466973358395831619506055788747364767371359587788794218287047767034280248134559224475067043286563075835901145253722629792664627131591042522754108746131205558270411744490792118308557574803759261479114894895943707315010453031333343901829348290249825820063898391846861325111889255038157453870151135414831721082386349375471772695772214235322055973146379080466705082475271785906123511437069585360232086897941845419862953737687501076245078947086340266260148204978444746775762425891080470227257962667890073344638465762710154225656983947625613342230079547910679604197347525312877818275372074271356532730819686844699602395795053527109927608603844479518427710170588279909930190644800643535148519456699673398232045774643896606028530455118583403272309588963631242544254841110275571409279371546063475792271218657598072773107679299056183559352786665054529467579512918763503128066601820683085257818749165426086420933692848466880132744609872870614523496815940740235603166620737028443714892844869198400799142562201615562206365623123889862552091525666144820267537521634605275060327712200704271354636524107169701690763472308664835695541507174688405761140796100114184177139772861141827628726952054125752093667985897087403901765901788031509970840974639717104747268390629126491511730177007528634710460473389043704471271282369604803398283854001390693361956793548033673315631970944928762067939947502863322351399349497378005935358214844945480894852316365028329811552453393187217481768686192302824206253611095482869384176604272401266659496650270312062531650012920173350912833513198513593146529864792678788917225734368957300279681774286285783947570636774759774080630474116041673856998486756267997419217645614436607701439737345099597758571993629807591669617069815779429609963176646683146401906285422825509390192502504150564156883564403894536380777944212455318061612780)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [10304662507381364878620179015967280,84415795567535306352132763886609211954,51427534963016345838142362032962218826473851353594663879484093,1812555804917993897792707175105,376352562607617481753766870996832240013590518282816349057056310326060146139853,51427804792978651814187182396421347204455252725169687196771268,421294366417029905106062229772697025112917853079842491511547143135,227985886358548056620783332399136098148922700913495277220146230639289509815274,421299992073450488936140550956082382755895599678724099135033484268,1043083778167506572131619629721422363009392771094224190510594068701582768133644089237202052095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6834859736701691394171775850442868742976532531196837865355038780868622831433097820845180761164322347510615533784465758442366582093537510824989870753891681916015982076405770249400525551408459386597253208429823597896447639168907858859577606767908141425379629564751053735535225635075196614857477990564317848303783599738050268490578142835535907768279086493030564982181957472210840348086877991811951544725153768005967707270986996956750000873996315703966987722762036480141399742630792162663787208664230885092870678438441617663080096597994337178076377427443171615229880250181586609139724245301478124284028484051106959615610709365874522340644942065269419211894217432065629775388199368101842854626504971419809699468458754796320977863760104449158436802660833389734557265966121955300088268620220508764273593991989706769855020716540545323071289533795810137190847897738772067210141803057612502481670616013231120778811670295913356044346088933695668444669114139924252793282850174496544644680738343738286334182523598171602335325000298322591874859081148791524116238213082762877899173793392120978040100824575713771723389949574591470732875848438503769790518872619938273366229501405824723402363818592308996134986919233775747847881740602927315142212213086571302770643036928308663640267743824152733220817161143422720590390244001033360661124822798280736845353711400194684037486348727827255772943512437130542334014779548304974682589085650615074204452726489832937373519269273152905113908559025219942500269900997126125986269808591220769540243782904315886381460892589544405643595232481378261713736982959225224711677692016033744490511973408781351917233053181173683628602815567548394481560144541629359167355874784926720649184060520847307553323707881983581868894540905714580939914447381319164978912702213089775421301197943740403843861968224562900115951370330326815215221803833403993065064722173608485054014346343951175845875236627898977502330146706102007994546094065022483913293493291778691782154665901448729215628122021226964793373870510992715104907776392268837588432683814819005954874599436222265129338144594381518150923503809370380971829818112504214653633040399866068694586291443141231896550190324964711066027644730620284182215111490163081921604753267626215766093072582709179088218453800832281950556114460578819621253457792949779929437130001070619729533359165802192565250718457491545638218526753167643757177255627514684174622898805174958865682687225422520090578190700614882082542917343963819793265500320502610115647356221100862665205761433238837545541245218252259241003039530455930439641073837953502123573903432154464776913988293669558726277014820814100758727627610749397522625380806141553811520171739402650144776011823068760993388124805281411899920113150072811401305215324531612650302873932921363559198907396)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [257527913670269359289574611,20527660606810860853213220136297966,11419005235305043353829027874583396306375321073,226096285172231957805475314,85080734143383199721572292067951683059,20771693252084477801469526782748148,51428270716520405343205460981134660294490261272301752053310973,304684728399063645894780415]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 9559954659721983864762648612365600206686139075589305310583771418814262189967663032710257448612347942158448617116761319901829506332139052250052685233814685151706605181339986310872773918153816561909389834089261180508849277800432797675502244720070397707396127449223729582014159087639319334521705249202247203980953857668986743541312728822316515480683571257111764013493555239974599693501890815438763612777851741501867493463405452439071863674339771138028722617129324089415302681545771511508432072358787950060302349161474714433330591636990401115276368154236293957800437937601054505737659060431197238794896925130922144472208062069352157180431100669880111799932964491615534470027671033504208371662213882174412542023686202175085201539721393715199599617879598049413049242653003997469210364134493664297987707404236090902446895941850442301481240940871441792339314058005410314679367694527448654193840608271466111351577307159865660353666521973564754392816826914657920092070242262630376027808414178753678773568465456643241317165476741723160106632106451679112905771602967374081642681061245864793074997170403024729622497733480553928275443710035246123371505194118713017281912590697040450668780926076085003401945971618371292954122592130861444512465961130532473636151044814508636948648636177523339538512781173122204750902837451060915821969887938767944943147464301448305098844100071380400173464280442567468483749327175825788587925134899595696865968067063491199470220476118575002229182716135145351143388590075650821318672191915272460084299119099418939062013228627179399482253638343646805835363482890873622002866829109362911767942009927646849975509742990011665443787270323265147880656036085789899769688285140759883061736316778983156205127566778144679321385128682971300757124096055828803987746088042680842905013558215395721565268760204564070081433889302266709081953139235658198469236513302957870137975331783747640779665707733245294747574459108877818088629446380165776832375346319911089652440802332592109797404334286267098329149211258169119307360636732752578242780917349896100515731892972781494928306101727555483378573952765251931593801908708343780345321972346335419522199165944067295160325825757355528415362444336479962884018607019562760445089902357446850382407472483102218673957468545747209000614290521969712080453252046336550287857379708948450710531258268929959898060359612187822530738826294797008673357703553494221530039925666055335531770693710952111342155908113954943521585041562369508605994112236448068337639654451426034721338876193608589061703385205279410211965716125475263482276162299102324371826439122643575804074216083290287802799464739908472124695241665185582506170749120645824583278474946860725888949152538469523874245935029391063967215970759781903895535475049988550347990984852427554290402774312495331782259907030473596512153858100512861851380)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3451282953047378930078965777068258269695734187843566699693391785928193,2525623776427347999349089084963,766335468917282724482655236521618307364789048870610482,37488324114002411824694,93547390213167798263322705176704924542104087995962,37634745028553745442430,3451269785193339105531486204152890023041543582927757634409194123601576,93544490887618915154408897711154967354618348283776,126291913823769722112944677404126488453,308312390509119293929662349,11419005235305043353813311838928406127104141198,93544490887618915154408868696935296603518155335677,93546988576528327073434257837700694249722390423550,421299188604392428057828972570115771551020915022388548795061479423]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2463490228217559920915765649614226902535007992642465475482971330301503095868340390876343778567400031275057055111799659852232526341717937683667927236126188778688036331617413317789688443993601304972993561451891230664850937873353530105659108472121352913975433277268432937308051522723734347728909655674340781876943708474149435891904860629746448040336659618830900650127098687798151162045632628661437791405618319314184659305889872000120157509084699959377508608308901350792142506397838114342650372680310161080739770910003071900969094922266373465673940008934523627819139247384031117541036135938471378329417876579016006844253089064007731314130856509092486511940755547754210656648669583912869459139526076132881769142518128744744319531588564106817699891690840859760155405031010123416578897424400969745933327125562824097144345910879811226897762015913141466585338285150205037342587656379765164942770552198855128151460827646849284506277905934043510158502452141276142103446560482712937238692660817871074351574867705981971875285448485264312653909516897453005180602095361020095622551023212022488991852961316680307932932408798999357481512836984322581900038274180726155528112335806855360539584611230810368515350177734878438610693308311081588399600968969153673782200117685017678704766103834087831390785793576631554945779415701575780304173125227153320835409649748197323110967956349910792480022227079662840220486142776186888423979571184088896870031697520684355132303712058690530210988375788167522416135889908572005503639449653088631122341408528155212610516227094669715112520483890441431283095993333937328018721436108907188870618071753165156061129034982394692147488147898614453045724285408465719251594357010837108622808086021715353950379372170867061196062472850705411085928056654829764112120949742452636948356745596126354621511710561916530524533506770952685218727647856322653783477185759959954831040669940931361125236872433133136729111429552159612131140887535563887368172421856255392439861280189150501447538985220216060372103530285399627579438812240840592940300565578071054324786838507939255298170914740223719354572078478754433589246709679742950755594407854441488807962630056157309614863657774464178749447119037569156450576387314075624957713058767647103390462965558095806075113079851109814844615664990215923950354182468536892913320695298757570729658523824198223079937503255215158865702328314191460657640026560516754333383260746023759595422917642292353242984612169245332071834386180076966968054057533431679320504055176645459633684108910592373287327286125039798430408907548045621566023425837610103730615056171796095133970927469337896168778373514125688310626018733074819029736515716221895240376412306958079373004736352576410182642942607738167575532498030811598313184503920862641151714469848745121493578455254257701622667048719750554651255654043900511614346309339371087960620182538561437155028004262991644636653061887454242158)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419005235305043353809671631861565411280791558,93547479192922694747143378877057610201450570230003,93544490887618915154537696681406317943719843506420,93544490887618915154498071716422608333697941678325,6277808188748967064205206341045128626360817285805691021558,6277664516926457060938061973178525387145825545342262618359,766334372791054726305466663004296664964995283847915768,93544490887618915154498080182297546545664722118905,766316469351374152945972811222556466940252190441122042,766335834292692057208384866686711529608785681431046395,93546587163114753522217712612623425808473632188668,766334372791054726305466603575921224349054313641715965,766334372791054726305466603565038678363233805923166462,766335836478263091309615991563095690098586588248189183,766335836478426426845738042025558109910153836989688064,766340949548422715368598589494399905800084451436177665,93547390082499369365682335206769075288305094797570,93544490887618915154597125056846933884690049706243,93544490887618915154557501304183244798859880081668,766316469351374152946135070490920985957052519082273029,93547390278502012712142890161672849169003584596230,766322680777956079082120825520274049837682649646147847,93547390245834905487732797669188886855553836296456,93547211583980312379665673194883420733337450227977,93547211807206210018337572890958743355212040153354,766334007415645393579737102169896765054281137274136843,78746241833207449958617067288892600218732346091509225362467084,6277823172063797603891721943042442161611144056120191920397,93547389989941900624650805480629601920229498071310,766331449787780065164406552426462120083722281128208655,93547033178018724134680548162692157234220450621712,766340218797604050581915774517324530487620779102873873,93547389989941900624650812734184519608004546308370,6277862065545325630610382109118108269252620996619759692051,6277859094312541560154548471402041963749010577673165908244,766340584173013382642868909804453623258525303332317461,93545605930326018174799482623167790051309019638038,421300191567440343945811069378634567133515399045834571798096554263,28272087579186976798875472506556032822961373913746461854705382306207410456,766340949548422715368598589494399905800084451436177689,766316469351379598794045137289480629821373302212307226,93547166982489915318419374396048026097030083291421,766316469351374152944917729680790810300893287217539438,766340220135654209005465891693783006264300158866860502,766340584173013382642868820579674504211399926673746418,51428221703601495814039750253232356072394181710334402086480383]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3594275452927842659536439120674484460267103853481862687333253154070404169634075441956939919551489495404666179378194823432885237338751330935128058397391871578275157656976865868862878097491228444242542534574323662761321353804603630629978611810837407354549190211456522265642851814488638614558574203548726425134393898634997826673596054694528924565962587668531336818220359876784889352426320569520055974143283943095915664503571472849107830152861741090543812313594385238102763957739433082788119219914822210703862223413706487331513594643046275623093067549549295320054892345238098252003350327874950312984817096630028722359906263575530875445447240877224392560813436485736040860431627522732720502526735127601728209502896410651048847546573198004988492465726635253764390513389009654164367334315315869891227403966547754213293153292031324743627842981539894938383363066802958922434855187510557086130011978547968494152152122804779884439050259381075370740267489418873106397135772978270590077948881072879774902969049776641354319811430316369789486170074071441465671452191268512789820018499375505560033932598171940077283881117734243947036868167344739319301887335319017841097561973293262160525066305763794846014894660151832157766918543647598827041059898347135977777776414179695713216513304498486934863987679505669847746988682908992364717670323544433985644843726170666766892133261841078311065878782704335202705846802848499229375841616626364054410907881831023829971284682333955438871845731033038016932162576249919139864783979121697019095522051657180414772140115978785701558479201692107827046669193413871142879227935565937563725328138877248659424899267485186998794346833255014106271040637911459746972712989591462130685475217531416537059927239090102997600575467184824507197772707706212301408389061611284662720606178250126195929229976001122920139732123266097692829632322147739958099188825646899799207612576107716743853242113854284870449146066171473270266683547163862696328205118061014195116997531168783949725817920296401581089504445865386072746636570384471603835096323931704231759867003204962065948544045932020546006048814562805469818594107194708251120675216123757945586618810566890384444891484355793467979762597967207781093866021937184254947225151994252286257884957270415766394996308204171448776115876985916898193770715832606904469088061375392804686861274252300538845444772975057353790710535939740077642719902662713430099579175853075196558388775842990895685367403172558278029430695659771103921120960520920068475289830852819167832707792440409717760146827814992260670750688954372996321403823696554168413638065297070497394395402677939678007923516933114843317275707557213549012255206460665849378048406443059197663908371695494408298485283719239979554941379815659730689958713825016303707936625146697660637806068017684683840277659026703646249367631422207318401820364331589456533920540993865563934721055496932368671587513794077849069880115246783623807916754640517583183519457158949931658630447234475678827964612400557233786068728187553682285168038915869933)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [295009336624980509334481440,25962752094399687247816815367072298,22888965194214718364826477479594327080127731173444876143521188393369661619588437781049,3451182565818722753768979246482798546255706798733505596193487463557692,3451182565818722753768978577460453225459152081825790366739342029662781,11240599273716798368638700259794992756369107521,6277736353020488975664969333055993480802641056837428751008,766340587072115705628339062522498400396212093060033185,766336930418920056050349816226450918850826553254652578,309521760167592153471822500,37634672962161467304621,276876482852898336198142638,1257893372483076767402978749103,10304662541237634246401288803166896,421299188604416373300654996637680278603615457258424506749130025649,6277865074046490699543838301778535034964915585231736449718,25962752021863399948954746429090487,766316469351374152945404814601416110912691026464254826,3783299521305122719464814521196,85080896194686101006411829217623583599,36602375933722696133493,766331816322898929604828591842085609809863363701681017,93545605930326018174799482623167790051309019638650,766333278002964000167474720720865728248945544847600510,93544490887618915154498071718341069717363735047040,766340220581669112976078354524500470770271772191140737,20771713123198322489190257431292808,766335836478333870041935546763496072016932396036172728,6277676489913423901881439547826331541198575719571501362106,6277664516926457060924768232540524066727777664667719838652,93547390153278101685237535607150993634112882781138,766340221295494407155214026907402174639100782957210579,93544490887618915154408935187855375408123838639060,3451269777761226121925536265826633019466050609872971147391391104936917,1938474340558784110688535874320283033807833,36749301304219056876506,51428123441304038294851581570620247815326958345699710865419228,766336930418920056050349816217986962373998252267580381,2535592586705766480247299550174,6277823170968831020091044835897758432965508968787825568735,37488324131624394468320,32470161148235592412130,85080734143383199721572292067683249123,297423793991242603572079588,51428270698574993719591184749417746564664111861685117229378533,6277739346175842229354146138721167970454919651875756092391,93547211583980312379665657478405043885389149809642,93546988576528327073434242121222317401774090005484,93546810170566738828449109829425604158705309232109,51427559482944999647751714339464215812655612774471175183969266,2436488466673677724692955900916,766340584173013382642868820636502872548754045677775862,766340587027514215231277816239426963850915370048072695,6277808205921655926113113807828168254661673478319539923960,3763492480381408793662777601018,6277676489913423901881439547826402868412228793051514678267,766325603781230740887957292324360732709356795002268668,766316469351374152944917997058911235343343888970296317,51427927413574008558071675299551515264730645610918340442631167]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 311354378486913184865528970542373394734447122292349372510643823548252540163129414264224414810833479415471005811549042147364340055945047222095042799784913692229981011168501612682497354123824256064303295364459453091328053245552191523247232634435948483235629151574686997057716152720501261545155275106074795155389147745690094805787025322934489623207372033270315136338224734056129402041580100697863479656955532229425571263399008796713597617662248133776756111937818811029017062936729570240743698344714921759400498170438596090372892267816886082051536282923919512386071262012675109075696244967830321354598577859427650818002645058180784956559527955650278612243076581380097639562828854548041233508893232174191393139574928504262080528316220090653401912817895617681848853002504310735021725623054455094529315831408603049226690897338083715495147176149436028767871739357189407710037361404523123192086090659443986501347596250436788019601444030053157223875177032328591795383199536875683145081200281239969695103756484547948945841728648143514666520724130257793654363963169700325200508950970536289170753267871302498312286956871782385521326746131512562601760618670118729475908484029131116190567288805699608147631638161307093303465772265246540926721451032553389237667155278390346282550646655819346449896961211994912314323772810777186990082954639038915001150114462435846805292302142279366558095526346235194224302800574518038491880565391530990344982000824060159797978914799672234586424603574424142590467272987379966893669044150676877793007659424659258541410136760347130316089351681265842485838781644806203150837754138197342667886803113377885670643504387032699057324599519321701167003663328367334889255392127741182400159616406808409912470738143351171821070945222319849765945199423831090321884437162870636979171659737566967203610842933896462157628591012864055157524349425158380952831336188673056625166513111163441632765939197958954848773088874741675257770620049985747050308637714197950192519508472402608003081301662335557755079790252624708344956791227822997488757158437475791937858917809540876151203004984086513964099703837773119472693552196276706364322164065302370576538025066091837033812674357417613361388873928730743016017138347594190189085620809987232329970376360791322571864564120640997022683217222231970501961684759797954243972776102874882102044991840206423977740623690782336040835771201310060584500006993796146222675676860005690853933339706586167893923452009938103664441906967346402967159759318218229304508187490578305858508613293189039907276921166327281802732027961102067467908809002249943413537746007340969190345287901368030242463960713045576630797630045791579703933329966021620556037381987135792697859811766910128115592165307927222242136579950224175895626764653063309417935188122935580958922576079991101512760940938427222897531376224956006974210208662484156189804724433688072690392296472660047945075211074190586207462802005235055776184244246760673988317922293714629427660771850703500349972014094707883785252664028672556850906293427345637203732411491003076505785708808447653493097658968693785611699399376437667987000693836506285186349310739633997892931835600075463065981)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3525934928721257509075531475999,766316469351374152946621887935485603534770949269138470,93547389989941900624650789758100693016104464722985,6277775271713009492881303546694212027212479605823708769323,6277811198347194997882353605080177741463376559648340356140,6277808188748967064205205772998981419001158159447997983789,210377887072750523273980975,421296978770342428099949436121588100824362721838055083931134241847,249915310332793356762895686434809457722,766331084412370731773900496682668675721082281856511050,11419337351560096726033405452321552459268795537,766316469351374152945404814609881100407187455186218130,1742361375101885261485782415955032630373523,304685908990675565065710836,766330353661552066322441523633172774365436603091823861,11419005235305043353809680634250984549287636330,766339853422194717191409718791667924898252010980027759,93544490887618915154587203400726895239387442752882,93547389989941900624650789764151225072281197653385,93544490887618915154537685799893349791339859848591,51428197013062986824357733460255292063791156664734582163025301,51427216215916832655488384118157915828436940029446900572499350,6277844115382260555730539801717344377893716373505445899671,33797822252425529306520,31436639010990706175385,6277664516926457060933409107206577485920096496116237774234,6277664516926501673320818251582011255468328918549665852827,28885518618802798897955009057828252,766335103541873391756925705420755434129793399957400992,41966945281213639809333664602005630835102716509750012432036157386759515554,766316469351374152944917749507178089281890251193626019,93544490887618915154408904964710227324764123213220,766316469351374152944917749509596531216929868248690085,11419005235305043353809671631861565412355255718,93544490887618915154408830008209943858014159941031,766316469351374152944917749507177498986079892487974312,628634167524423369639441323422317966638217436804369102078326255017,421286934304043304903439849433476855514190521544500950011705470378,526612884970508595025833234103757204697419926113060000944299486635,3451182565818722753768979246559042400372446826525910338328117052878252,64283799434876537478739408459931893616387038353554709884612014,766339853422194717191409718791659808294830781758352815,28272087579186976798875478353187090121095415053656645607903358691788500401,64283799434876537478739408459931299401541108620158503352184242,11419005235305043353809671632203847782007483827,526612884970508595025833234103757204697424761816338459460998311348,766316469351374152946459628658662293129482958315367861,51427510443087691939308240889778254758208261466484755472887259,315252878902699203504545501593226709604123447424646759111991392534712225464458814076276843245603399426390113104211455]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 179167635369972917045250128341288505703381910454236578656474156506555902787599452751158598478089630413557667823386571372079326790439500176536843205312664270119258945033968639879226999841950754314616166411526168720853143795976116251595647719032739671704225068695548426831890641680856559029570146577439405833143339712463087782007271921413334278794307654233445949894960021527583330084779800781427182938466734775229557737362562188701604677584163580687164533220894035626537729093581868849287894125271930949554338934754333603308680298426403957408815210192304504132530736603250990992287885536696163160716711928995513873755738489425107056689680048195055364269512101885750596108969265934637809242699573486603674367711508269323067294806979078592313339565037237054068533577499846109898455478001265878197638153910420690710420068352721781277320001975397845575811401822258149238548044212215313791097236132830519807510022399853112578560355098034849936182395155939309373950834911229540314697775236494598175541703152160812989453466378133919209776538594122049551299240909823004426497181411633116836765464029463723983657656691018563611263076247735382898857110490899488137841339711366250247279194323764518850824760620106765312573047342921421930769444118450855818861513320041267600661254064789862408065647977662412003948904365146249530853295563440828196611794882512500574170937994445318944579084470064369162780576314134766082643955084265202261022669036111655642511652696600724985821864361455306860630704355696427518633643605818700408335793388754879639313804786656642708774721564240116006076579838916471998469850321466437526964255392201302357421931583431455797902782873444977466225069406507799852409270590950842388633642009848472410257290942647303065581608792605821564348729338545638379410732183311841560601381731407510538020399055360253741441027859314474688931699679837849689336538607753636770475325685375959685130566059681889084167903920010145781935418046341653037359765680033195685495047216915699352473350470793111298545628947488764387863416726978776685067153041314871294431836450687472219327869486535693229163081075094819711151216823833829944747515455126126222815569398340992047768230967896986805480796435115292463250321110920118261659439346647276406005012362720129564250669890722945396672091527113034119050612431402125010712861369595526896701116784519556930888706209678033988266305454204110359667038164431190649591693592436117955547187786994230036371772608432204420510233094627872300905053384969301056961147195704711286276742074485615130378966022134039734965002129178305789440189020010484290713098664409837245229120487718892353852550740285795228614727227570093701193125292214981377462044909975831831924117534406201534006303360177230574483336803937490337045778716867891237989817903604375015622083854776745786100023916756525220270603609993501924892859071709541641627309169331471985649415626482727904346895606391440802781959176429615412229540980653747211468106813888852940618226621539239801286482126890086305226722994791487444795273150443797636464368307457357159756870154066323400900241563130001989467955208312742455822099959091509193914869280100137351456871317234195694034897372084278660426123234408023959632443770174)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11419027014041464830154726854679574686659948376]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 345 s15 11776 (Replay.Compact.unpack 345 11776 32348470327192476787232172432190840693214774897866189347295567017848560956874402346315143899640421519662529956184720719694929728968977774198438355866382704464013419549356935354986970040409774909677246745572610667343177366434941027040038724922335793363597633326588925724089996129042692569048263568169853394127923187405337311895743087604984751316091672369698156711541203137509414142326961501308805218521457437048550963706548252852999166784882015771209164992068770718680225064814384053892984819730313972122680164268657084072817489089843275835029030250264747543794021967743036169077362545461023604529559743544239722218215152524560556305012959750754124776922544780239234152626174922380598187416535221082789382537114457279564079532503668282836346517888684140402860842646425225766055515248305563237403070315789009300539534831948633472379706553481267960077424974998529483029770222659099648971815883123816108953433630137720520079999662806370913739808246874652983722776594440764635708922394428288264539531088673893068369731831561548846737107224776011380825306393799413610671626950355161708719574264166028121732537129754843513620867069738229402745536637712897209907018556963966718107571690733702394483264273347671851544554780152075104661702058179402803009324001983930277281990646275836409383474535599506317006587877131157715968247465556188673194884107552440223036980823628281655112557309978812093532081614394252956915772607019131237197020797248522239382205935381065452392242079355221674180488068372872283623465998224594162844846422008840526663281884089978111446541008410538601179688456364395780567392252401755084081212486269538546880465621480039638759632000765266587374053830532529211760137963678361949555364796416068883392621471975492893837899768994258564038403989468526534695305274324694943618346253013777005481592612636312615313238492160673978017811213141034478523306997935418388965853017693)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430451889987267092679632144249933182575987383862085652840448 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12120
  rw [show get s16 12120 = 115792089237316195430451889987267092679632144249933182575987383862085652840448 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430451889987267092679632144249933182575987383862085652840448 : Nat).testBit i → i=29 ∨ i=40 ∨ i=44 ∨ i=65 ∨ i=156 ∨ i=181 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430451889987267092679632144249933182575987383862085652840448 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430451889987267092679632144249933182575987383862085652840448 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430451889987267092679632144249933182575987383862085652840448 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=44 ∨ i.val=65 ∨ i.val=156 ∨ i.val=181 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
