import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 7379454317793297612932) (leaf 1138699))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 18143082815497) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46732801155093))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 117108257235077))) (.fork (.fork (leaf 6641530511650192507012) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 7896026202252887867526)) (.fork (leaf 1253401) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107194376) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (.fork (leaf 50031738740763) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 34636831121431) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 122606352326811) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))) (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470673))) (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (.fork (leaf 106113677861009) (leaf 23641983311875)) (.fork (leaf 94019318472835) (leaf 98417767637123))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 29139809902627) (leaf 55528088969251)) (.fork (leaf 29140078338083) (leaf 55528894275619)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 55528894275589) (.fork (leaf 125905692565667) (leaf 125905692565637))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 30239321546787) (leaf 30239724216359))) (.fork (.fork (leaf 56628003282983) (leaf 56628540153895)) (.fork (leaf 30239724199971) (leaf 56628540203047))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 8486322021408760414342) (leaf 57727649128487))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 97318390292645) (leaf 130304007577771))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 130303739125901) (leaf 6936768500368374268044)))) (.fork (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 97318524510351) (leaf 131403519221931))) (.fork (.fork (leaf 131403384971407) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 26941189333009) (leaf 62125695688745)) (.fork (leaf 26941055115281) (leaf 62125695672361))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 62125695639569) (leaf 106114751783085))) (.fork (.fork (leaf 97318524526737) (leaf 106114751783057)) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 1466419) (leaf 63225610018867))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))))) (.fork (.fork (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 34638307581975))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 1515577) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (leaf 66524279136281) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 136902151184537) (leaf 9150418326558640242840))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 105015911211163)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 33539064504365))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860061) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570810909)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 1564735) (leaf 34638576148527))) (.fork (.fork (leaf 34638576148511) (leaf 34638576082975)) (.fork (leaf 34638307647519) (leaf 96114251527134608856825886))))) (.fork (.fork (.fork (leaf 106115691405487) (.fork (leaf 106115691405471) (leaf 140200686117051))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911243935)))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 1581121))) (.fork (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (.fork (leaf 5839069255) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 59929625469003) (leaf 121510062301387))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 132505178579145) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 51133264076869) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 65426780905495) (leaf 122610110881991)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 119311307448473))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 9150593986187843141784))) (.fork (.fork (leaf 1794139) (leaf 51133398212635)) (.fork (leaf 122610379350219) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605853) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 139103053766869)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))) (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 53332690051161))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435217571))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66527500754985)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738633))) (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 66527500509225) (.fork (leaf 136904835916005) (leaf 136904835899593))) (.fork (.fork (leaf 136905372803273) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 9224444023324234498218) (leaf 1941613))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792233005) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))))) (.fork (.fork (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356))) (.fork (.fork (leaf 1957999) (leaf 62129856929839)) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 1974385)))) (.fork (.fork (leaf 62129856946225) (.fork (leaf 62129722695761) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)))) (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 134706483732693)))) (.fork (.fork (leaf 2023543) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 65428660215863)) (.fork (leaf 65428660084791) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 2056315))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9445872510601273245884) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3211529)))) (.fork (.fork (.fork (leaf 3227913) (leaf 3326217)) (.fork (leaf 3326223) (leaf 3408145))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3522833) (leaf 3490067))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211543) (.fork (leaf 3326231) (leaf 3375385))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3326235) (leaf 3375389)))) (.fork (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3440927))))) (.fork (.fork (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3195179)))) (.fork (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3408175)) (.fork (leaf 3375413) (leaf 3391797))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (leaf 3522871) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3211583)) (.fork (leaf 3326271) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227993) (.fork (leaf 3211615) (leaf 3375457))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539303))) (.fork (.fork (leaf 3457387) (leaf 3211631)) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (.fork (leaf 1138823) (leaf 9663807495))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))))) (.fork (.fork (.fork (leaf 10604306462) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 647175) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301927012) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 647179)) (.fork (leaf 1138767) (leaf 14227767307)))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 86871082516496) (leaf 94567664025616))) (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 9664323600) (leaf 13892714512)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 102264782405656))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (leaf 10603847710))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892829214) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 102266124582956) (leaf 11543371820))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))))) (.fork (.fork (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 100067235512366))) (.fork (.fork (leaf 102266258800686) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266795671606))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356540198966) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106)))) (.fork (.fork (leaf 125356808634426) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 138553498501216))) (.fork (.fork (leaf 139653010145376) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩,⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 15] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 10, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.upC 19 0 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 0 [30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [34, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),(m.bitC 8 4 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 30 1 (by decide))⟩,⟨(m.bitC 30 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 43 2 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 50 5 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 26 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,9395408898,5100507139,9395474436,36243148805,37316890630,39464374279,39464439817,43759407114,39464570891,43759538188,43759800333,151736094461967,81369497767952,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,340888606314523,340889143185436,393666775060509,464035519238174,94567933251615,376077273894944,393671070552097,23356280866,19596021795,23354118180,27649085477,55572729895,57720213544,53959954473,57720410154,62015377451,62015639596,57718050861,62013018158,178140481753136,195732667797553,230921334984754,195732665831475,230917037920308,477242008440885,477244156055607,512428528144440,459649820430393,512430675628090,398961164933269543421546556,58794086461,63089053758,55033827391,63089512512,63086891073,34536232497912903700547,178141555494980,239718501879877,486040249208902,486039175204935,521223547293768,450852653797449,521227842523210,486039173369931,521223545458764,21745864782,25503961168,29798928466,21206896724,59867893846,64162861144,195736424386649,261707122053211,490440443531356,477245765029981,543218612277342,490439904563295,204533591281760,490441517404257,486042931925090,490440978436195,525629111111780,512434432610405,525628574109798,543222907768935,525628572143720,239722258862185,525630184984682,521231599505515,552019000922220,525629646016621,31947657326,33021399151,31410196592,31409672305,31408623730,33021464691,31947067508,31946543221,31945494646,33020809335,33020285048,33019236473,26577834106,26576785531,22281818236,66311590013,67385331838,65774129279,65773604992,65772556417,67385397378,66311000195,66310475908,66309427333,67384742022,67384217735,67383169160,60941766793,60940718218,56645750923,302267762492004626020765836,274910391472269,266113224183950,266113223659663,266113222611088,274909317206161,274909316681874,274909315633299,257312835670164,257312834621589,257308539654294,556419732115607,547622564827288,547622564303001,556418657849498,556418657325211,538822176313500,266113761120413,266113760596126,266113759547551,261711418069152,261707123101857,560817778692258,560817241297061,560817240772774,274910928015527,274910927491240,274910926442665,270508584964266,270504289996971,560818852565164,556420268658861,556420268134574,556420267085999,560818315169968,560818314645681,560818313597106,552017925607603,552013630640308,379611858025047785011482806,3723878398533908715133967536312,275657520292919820109484217,33945864616760112255164,33946116849130403926207,374793864665728548109258947,295012731564574974149791941,2525699939344351588941450088647,27451673835331179581642,309522645737434884140306635,3367337155829698736959615799500,1851340786573205404646491160354512563736781,30506011840789485172599468301488334,311907879299243541086212304,23909610725211147210961,2416152787,4026765525,6174249174,10469216471,36780085465,38390698203,40538181853,44833149151,3490025697,4026896611,7248122085,11543089383,37853958377,38390829291,41612054765,45907022063,120960507810032,129756600832241,116561923903730,116561923379443,129757137703156,120959969890549,129756063437046,411265404080375,411265403556088,391704363136410020340699385,391706724319651455163306234,33650536567599693697275,394124871286943072905269500,33945864629959086248189,191337842970878,200133935993087,186939257491712,472847183614209,481643276636418,481642737668355,226526510551300,235322603573509,222127925072134,508035851194631,516831944216840,503637265715465,516831405248778,2525699939344351588937154498827,101210296589,2525699946428766109927489310991,110874169616,37635807919851809476882,379619974628471217820340500,305892768649057683332469014,116241502487,111947714840,111947911449,3733767402735228284338795843866,3060334074553449714211733901595,80427868161524523740622294796955423007,20203726429766389912307142815322405,114094936358,3060318349957280364976253833512,28558900489821163078034899138744617,473913975381508598435877162,494455678061052546466844972,24339961177120203982164849943744813,24339961177119318538449310005236015,2416735834053376898483818205488,2060145022143449308805405741361,113021456690,82956423475,1911609144309572047243131523380,3050424500902124420003460845879,2337464144601039569515252420920,301056917940763964056211770,24989077512599129068293972283920699,696978715322273208257674721511243397075262,85080409585215455019622469322819801410,20771653705709708026163038458679621,85080409585223917500413821525277937990,278084965896596592349352264,302267613945190947773813065,3268312835528038054057002471755,126291426936989628764777006963582243150,2941442254491758925938220601681,3050355591687630447788254073172,84567363926,116242747736,113023684954,102284235099,110874038620,101210362205,1709784646780773366659653855012440492937567,113021522272,478750269027835068952154465,3723878398533872666537954611554,3773396000105323967912179667300,37783490022612003590503,2198811231504886504404969623913,113022505322,170161387127468202615645079795671437678,470287788290532664729211248,470277161668759962972721522,67797605706495997883648211980384342390,84567036280,2416744297419774144189433155961,24015571433298488652639064568369530,105505788283,3763492480381354750471275680124,111948763517,301056475002715806500065663,309522645665370692764242306,3050424501049752422387882791299,37783526058004213338501,37192671763905632932231,111950074250,4129922732009881355041239863691,102284038540,2535609505025620494823520702865,284130628156466261864092050,82956292499,3525797111177821447951515521428,83493556629,9817300338970708342938067867996568,1611657717199513346395498225260609390678425,284125610047548079492993435,10385831768338971542009828030419357,1881880445346907620353327534494,101211345312,1881881656486534708601947722145,3050428136091370625695795515810,2535609513438380695726400180643,114094805412,20771713134083672434164164746613159,3763492480381408740881655828904,302266581756288516842918313,3050406367162458202950262493611,309522645611314291016176044,33650104160455031427502,75729922594317519256485578309858745209281148339661022053994946,24339961175909654795021939850645956,101212262853,3070237586602492414317411733960,3723878398533908730519077163466,308312391481982579375968715,70456386216624323759461067773664432591,30506011840789780536712606355067344,23041728506159402222755218484400593,372358007887384040822149587,115170382292,3367340786149004507199608328661,3050356800613450062417428124118,3050356800613450082208637424087,30830530399284500837729454481379801,1938453072505124126963317885601132298506715,479948568225676996370371037,361473837903443337249165791,70452816175774495827795735522111001056,24989077512599129068293976579412449,479958604479581744309408227,400169500385016218778800612,70457359891139638563532955323616924135,115168023016,3050424501049680358194627777002,116242682349,85080734143412216007620653001469497839,130087472816109308461992601534741739686213767533040,3773381483992360453135567294961,24015403004544226530929624579445237,1938453072505124126963317885607733932200438,30830530399284500837764636974944760,3733752895034952956850416652793,22716853402797709424417319644860923,22717170333583424789525594194350588,114097164797,5263542163842827882389226105848655743666131455]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 165905853777819836051759269434815250246297531464666857901567738424880015200915959302381625317797122141841938815771312029060286109004532634398105391276264577664904347385139794717267058393494844418594845810478677692691157672577714323329615545508904169827202592866782591381191561023096932874587050402326377312615201285608044076742721520886482795463301860276288901198349530528224859507678892840585856798853108775798929583789842734415051784206118975555615907865802637700026620521419288267443167988010834088295002326923864463437495426291021116661513521883407628638924719752041826055239963504433352693716662339387804425500052393524727221723378228932446859969079707941887891197425268002345916229646473083129671589706891280604258921623224259621313613305722491528704482755274195937135226378785414885366212539007778261896678943033860971475864407307179470217596820641111894665663352634584447563826677808647714670532838616047411426075117113967446301335545710783043213324358573321801448363560868238284744615934179406650314495804819394700753057003406593888546420203041451104334719569142131487387186781462406420693895328075297372095192602787112837937399225648775204180905761482296947018396980832609663348659482937660515997354858917408171998788615972840682614640457426726937866772880295289184357321845460169652421789960240339371499173463262177479472136897211755155004622659565910950427174363978999131453628005854421702308069638690562667342223844671221392558456864632757037804088191619852700824344709423954014188640647079921076345111046166493809975763512668694982381494609371140391154854850619730912293379631398293326152602330087276968019052215702101409929659644062528859753506982916300401268127597723253664729466436556570093510710753331954132184088291565762528859978030163334148431033495643285746692108320569576096675287889271563689144500059161600154007811336177710371993835219263239571912544183485920113349222975910163553364302743834451652350917325148561081292845111763703334555170888737172527707238815065535411599317159836001281420507710486775690089065221923383976588467828655794668440200367288017619067701748786039666028000481987757382480183921613177903046466460509314026590750759593397891318164171763163660096192389804227098299280674318138514547025593745230863197427720708543644826304479792736779171435905101268981988822091627345607032628663125290173715539959403822471199396873528526069369784052065657714083888497892937481822465562995433038989378741603117094428118283200928882003674609186427340856821380282411046574453992611226702080755835147916888385564142934117528039532805985532441890383356501343280573762664535349978038273300485024305471181737029972252742659631154940630705534055605347228592847380496382410867920849352274524199115651945637040579875841083440595685039989839160789264274132080323246107280365476806600313471349036176910618040577690024616660623714550296987534835711965374551955746940200178988791341582918758154672132336867989796089662133727644049225335535500609543790721516266464791137231786246030356085986123237819778932443175643105860418644763990249407986592423028107845644368706203003896802643161692056037397514951368197215713469126352715529390728155380862755637685772280776172598961713265378498667578409744907758968410281955051845125790012882995738729428689811054556759140549080124216135482838829390113983249000623946209533922184486762315580867678678138056197208383365969221318919292813848178965129233141890179510775352034817779868108506828374873309570203230926929804504086245019695354049096666520497524496581072490548449046591236935874878567198567410442293158209404021030911979399979105679219062156955944545529414749557786249281281310512768511379557339637273445858570887933430265959299260841502217233915837046002871710528075634094510466093423901603841733054175816701742153519791008435054037814938055013988315596289445046986278036196077562577248975980878938237210041388995153089587544610353804991109498319312442067115350148948808645042332613193681346925172292707750931340815947831423383540182554701998733879600901428690208143577825579933384590192852043642171729618306680176666156781068203919930676653101088822759271815611704246792728474138133338388228418628290005788899595142162084983631574741997240771751894770792238302153925481666137335374105660935372802)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115168154139,2535607095586705468456820970019,196735561062738976304148484872591249957,2773151319101256880726643184166,3723878398533908723922275439144,309522350517419321306485293,2535534551182082505856134976047,2535602251470738844641315820081,22717170333583424735482398665904690,3060299007143878265344639767092,82955506230,115169989175,4248750463800889492696113746488,3773381488715303467134850044473,3080135061402197639036995768891,696981374102783336583550534367036677165628,25475914764209097614608468057952832,24015403004544226548948421135438401,23041728506161468258095874416710233,85080734083956028483959120700346536544,77103986340849304360926141043612717773,3367345621852282965716307153614,28883270503974387380156560709915378,3763492480381408725488492253939,3109780340941191465814249509620,22717170333585490824875045145940725,3763492480381300654490599133942,3763492480381408776077034001143,374776154674522877107835641,3070166259093691429063660081914,4209121870120538982411681272572,33650104151658132509438,2476177510334501825987165655807,3723878398533818651929728488194,114094019331,110873252612,24015403004543193405159708329284357,30506011840789780320504639868670726,249922448552422044946299815446302036746,24015403004543193405155310282773259,372366714822651027402134284,309522645737434884140307213,116241765134,30506011840787714231125196656087823,5397335743342004957008384139956039195459457808,23041728506159402222755220095013649,356648170878889568489378580,421299991828212289917619468258906591533840795238289410897409381142,231611126127957183462288211523912050903241565007962084736638326379602632413980,3050424501049698372594478256926,111949288223,2416744296976998197031158059808,3070233959382329738058779628321,3733767407458171298338078069538,374784271350003903954096932,189424401348636873194902144500269454125,3723878399124258614864468775728,70456386216624325530816945786311742260,9317956058027188911068416241286539404453251273538647954232,454574999821002989960434490,379620269776376397172642620,275668146031837441188991806,3763492480381354750475570647880,114096771913,23909826915584906826571,302267467254038449236808525,37487062855415949398862,33649779844097590301520,85080409535713575534448343484636205905,26861378024972473799507,23909718829193849738069,34684040540910610682711,33059484033738884518745,2476113429001218344082526770010,23909772878986988360539,32321614270791040504669,256314707179050564649096030,37191554706249824998240,37486702611429177889634,470287197922664710911759204,459410703171527897864082278,3723878398533872701722326569831,680637185043761743939122031412482794525544,30506011840789780536690616122512233,33060384698677232178027,270826834600862953365214060,295010370093067964573193069,374785156793719442012574575,421299188261110444344671115977502677742861844979815344193112281968,468280382616925646485327670351186534470514,421300192842632296295466762189778741439818595670617558231362212724,421297380676519947170094658519838350924790141133383219510409859957,51428270737485646910585642488550217418417139853536101957276534,51427657670423073676114120833377477722394106292465042180707191,51427902869707785519728871077151440067768642009887217724330872,51427510547859457323588225717357614087629901979440521438729081,421299188334685198641564573478583524229102506235031807991745516410,51428246148714055359060890316146972812756187144238220861936507,3451282953047354517914501240528280119930999658236771781919826684842876,51427510505950166497885053527550263054789616652551916933256061,421295371636114803770666960259993766645804519770653347225633985406,28272909946428218007808122143377301459305149904971169285067045517847860095,391706724409732243803739008,3763492480381408751883483222914,32174472690159508329347,30108185147923100734340,32173968282603196322693,32174472685761461818246,34535655966782998516615,34535439789602838221704,34535655962384952005513,29517817271173190390666,31584104809011551474571,30107896891158669955980,309522645737445879256585101,360275537912893099765470094,340930363831959589640278927,442485446296811935570006928,336094069753274360757031825,319167042135229309839872914,355439244482743809409618835,423142632894712303955415956,3451282953649882724724564592725657168786259750929582225228781761500054,308303831273901293110203287,372364058473490014717514648,454574999821002981101966233,1198400920284492276967687263130,1267801729533547841065361478555,3763492480381408787059264885660,3723878398533872686328894493597,3723878398533908730530352501662,30911660032861337989466484223644575,35049271596843900279592537636475808,615297653276973453119082750339033361290148,696981374102595161235098419262847787504549,493256788495342665231176614,493257378863210619048629159,4278463445251997265129083442088,4209143638755366494641562391466,4248709354123799555275068380076,113023030189,105504936878,475112864947218479671546800,475123491568991181428036530,106577564595,106580186036,109800559541,109799379894,109799248823,109798790072,109798986681,51427755750139150773044348258750612133226920299861592964502458,51427755750139150773044348258750532905064406035523999420552123,51427755750139150773044348258750394255780006072933210718639036,51427755750139150773044348258750691361389434564199186508452797,51427755750139150773044348258750324925091995321053651013047230,51427755750139150773044348258750473483942520337270804262589375,51427755750139150773044348258750493290983148903355202648576960,51427755750139150773044348258750770589551948828536780052403137,51427755750139150773044348258750414062820634639017609104626626,51427755750139150773044348258750324925091995789454403760460739,51427755750139150773044348258750324925091995339094441023411140,421296175105139923132779300935686556058524808623418400554598962117,421296175203237601796062084284785226796918855912732343379780604870,421296175105139926056273219218437752874547401400674747600891450311,51428246178645974266952669627980638953839702520357550411387848,421296175105139923132779300935684122169372370422967515886106710985,421296175105139923132779300938345661087201957222769668372911002570,51427755750139150773044348258750324925091996095699178421654475,421299790960956756447307384101894309019207840455151962178844529612,421296175105139923132779300935686393799247979410055004578542162893,421296175105139923132779300935684771206479687276421082198148125646,30255578934535570723791,34682797512225863111632,4863953572553266131,6277772272711649662629307687185156695124012402545171272662,6277772272711649662639941511151436022107242859027414029273,19797969280834683930549271726265307,421294165672377008425749813843132205463608575175400219281353249759,3723878398533530386369204687843,3070237586602510439716138193892,285340734711818994744169445,421294166138270620818355563149482974725781402300963554189359616999,2476148492572930182314990343144,37487134913011061199849,421296175105098014938481233730728401323069020614933679188097274858,231610021632804523140517917927166096570080967891661944578478429686082461766635,28272707718851824614822197233724662518693991106029402710593658925236524013,696978715322273227600782983254887592301551,3451261559479240609519667611055797265690760057579650868865497083843569,2476164203885642158507327034354,2525624985795799388758018593781,28272707718848208391176503653620018174903672873416845144763522786339492854,308312391481982578569745399,2476167837747515523384649094136,162184964348604980624268238839980659706,264782796933714012697236476,308303831273901288814613501,411048357058066173695497215]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 561779293329243437869990714339440288654701710958060447851832659870038771563429328462064811882925348966300306120636324980877560235769237315087273546129556033685007470081366976360487334561725034916468735561308065210639666768133932231344187079203634507433757376781622782280419868671381674752405408808612345953105937849566620619462580660851113547453834590364990352282762335770272644841958806188854959514335160980238075913076324057057168576888193411878591295978611815720017302360136347781178802612574048060325148492442274465698870926270655759987247943042270362885758059168696377488459936215664868165479315827707110740106323670121566883313460855445134104638652953671654386176884894401481029880423888639361178044392364081224899535059387153834592205498790531868435332420353766471847969703152779668031053093897163785014588373666337535595872393797330321676215022020083824918073288642206495389990420464868904868908525804495075056785467209473728387156413450843551246758597684047506988586248350051879328439810392918084524978158065582464877301220860681458488945701617763796595830480833393060504846725708461054879725127541454221409802384943148490561068687912363419102313232872450921837490632599973651662202844502247800550908082637638032339882452812325638794738173098031468702667531897719590702707357779672376296129178060585717774879701774118376788877229477249684408873769912888898738571576595497746306963635331882859879110248774994479317585411787556284611661511438601483928239369695604370235347343615823344215676570752258171034101242706785179185199813151460553204682356673963415590895889322765216741779587265692544730747133073458574662208978978476399564639228155661735311808781742089780645150717715452183103625327241765332349474023377483383989321188139028766035896277676058351518905279644623802543150352431918729134116706332075842440574641897963058649223304398693871207891325735019594567101768612261664164461717676976432268527382294590449163929786939184005785905132548944758218938606381388610508776172673047579775945947278810209620733363587014329065345734353336925971953641162918537468173338801188932675861646321056459903640399671255392124358124315514524708992074152825219864185843694702810276643524800231927276193823369726156670517992889604218805135732215398050850258157144282039165918355641972057176252053431440940873802315186993194435649801978466986284401055580390722266651332884859836011904323832559912474964221930664693650769190179399530479522578119739293901014001925410531881093386491605216332969032607247808895137770785139740221960183762006384600103098813179972641047962085823625413590175827963358936273452055546432357074567738305407364248907559877726568048700922110878502491563209817894119251827308103932149142227305303040041557826027298603203277246760641524748767034171074294443218578059502898968685107252702480047422605343601432638030616836972876917328745481263877959780348738914111555322716865315104613515410573755536790747408235396936263028697829525537122045705338023243769364171711577102022752408100518660677992729440400249044388508089465081282816411346189691326826284592206599326323044627894234616075865746108585443119072134827702813998862310882685894573144701062023636936787199802688066870393225660093234359115334569774786407743140608125677208095500391878093549458877082170918130229032807789768703561732751325902501281697131841932565916850392163987253188359122456608463477567447140333161855219138945068563568477547972681404822761635362872240507731697612026590693388008459533917549231129043190262519952871613552700397843660163772086836986619062346052140460817915810021366631526477241291960925491488043032328670192)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [277154422952952319775224271699651990531,373576969906822835255120900,309522645611320888891642887,277153449070441320806481346283101099018,91546620941,5709649634589860699391478786239914146945471506,3060342538067312729345789694995,16772098718084716120672189343005754373509878807,77103986340849304360926145442464535576,279811905220486822755186768686405522458,4129908214716200112151453111323,28485214011174031922212,696978715322273223973710376501422668944422,3070237585569438710798272664616,102285612073,42388588039088110638547471222378470547784763151409,3723878398533656513547049145394,277153449228916991009379161167478527028,1248192555935000891037739943686800927867485701320021060,24339961177118137820708011818652742,304682365432396758633714759,29856974723800044570495395517994056,24989077562165678022353925388538953,4159633292952730481638818845770,51427510547860553449816223894546266851254439191705263388136523,37192005138780329481293,2971262829455368706821523379278,80427868072397680304756257846635304018,3060313513663706087305293993043,82955899988,3060299007143878265346250642517,61149356139072222536005628373580256342,277153449228916991009307096971806905434,33649959783549092664412,51427829339858858878927774328637873061560705936466731359704158,37783490024808610927712,80426732138609165279380033112810230887,658865095573719212305854200108931993080939,309522350535433726526887020,3060328028448395935792596391022,1897363772773511913228193924296696820031582985046248247489401998467296547367195759,256317657991490438823842928,270824768043038771034100849,3451261557470494494405948851420359721753316701240891796733311623009399,27599608148458812937337,3050424501049698372588841571451,470287197976725500236960893,357857391305911442713318527,4040787420632753455921579234444,1125473186273193690495435806302118689965776031868654736,287759176754973586400646290,2069121502376488532258625379062502541661333,28272950379765798892601503704268908655688298728571250853143580215750857878,37045314008291889779864,2337507670653596706381431477405,696981374102783328122250460749541778822309,295010370201160965587342502,231611125993132763741206841986312143982374721083089956387112050338095357138087,299849025210844260129281193,28272572909241845294050294065213316456207555296142766421235935223049262257,3451241805188112467992442244616840734490674293216352053583779965342900,34831632655242214118584,277154422952952319775224271699652515003,309522645611320887280112831,85080409585228759254296400410623382725,10225193418219527299371861103900852836386578946086748230882,28042438110221288936680,507767735956113064852329705,231612340929677324151007319523424968627297417988692382577435836765869513282797,10385792179644418643879110057628911,696978715159984189434856885181354175927538,227305653569584767202825460,231611788709083156073640091576871796837043275001491144932284524469256589317368,302267909669627256764175609,3733723879634402301873660237050,30830530399283172473986774311245051,373576969978889226459944189,696981373615926269470915442552304879703296,231610242596570197457756038771720317406626295420526134897073301450873092609281,45676966728519847455252540986664868638207768663301,337305357765055501694080262,28272990836139840732863017144653844585590196685220418029370286305969083658,2337464144601255746696218023179,85080734133492979066594167933251491098,3451263204983920548333026412386441709903940054699570190296237235672347,51428270710547248419064783866823739315243091790675601276179740,2416720116099134423836301366557,3060342538067312797528396535070,24015403004543931401038843736167711,2357324384901914691888170341664,123626479682905264308842688850356737314,3050424501049752422387882267939,696981373615817302942164531988236096935205,22068053988432650514704654406128934,9817280525885007812789975659812136,20690514167402745472228194331530537,1238086335986491268133580739882,34481304692310739782954165007095084,421294166138270620818578679513757957587956179666477232464872772910,454574999820996384031806768,3892234614885201898028365321522,3050424501049698372593137063220,24988522910625383073479552463050037,4050661917871631396599383659831,3050424501049698372587767829816,24989077562165678022353925388408125,309521760167550372834743615,24989127097901136785827552086332736,10142403264407387126731452154418497,1238086335987229873867779773762,167501226868659005467063182770113385796,304682366206947704148235590,304682365954746121257391432,188758245887610907264672341348112569675,3763488853161210035830299432269,231611457276965639420693186339172359195358036847172868350885194134682157880658,20365421138231644363140675460994389,5620305079047159135321445132250311042361595225,3451250038938519611346981450980497181904814283062996156741364241831263,28272640318979330852163524449918287393095196775843272784920675592843466081,421300192842632296295198984464018824260796707180945166363630933346,24340010752750362402902629859857764,3451292826476629115644366885355743772694068591016099585093314905281898,3723869934872201397276067009900,3451292827280049097917650440922148553022918435382848363980653669029230,10385792168764824173152388099904883,421299188653444271140732797492202029282476467977829120619236463992,3070240004454149668973682398585,27599554059083795338619,24989166711981803550128392893142398,24339485792427016597706669793252736,308304569161698432016258434,2227012519653604516969650643044061765899651,2822633862414487352197232596357,20284568800803837126079475362960776,224882634734066326877934985,295009779797257610433041803,24989127097901136677734560738088332,577178715886279451109385750502753301632398,309522645683402684265076113,25475944549723441243813280402445770,454574557099165003281634765,421294165672377008425616042045030015504804055482789820238184486353,309522645683396074307818962,3050435381382074904257051629011,20771713137714582828477245588116982,3451241805188112464999287292825566458715109451920678897110808674604541,51428246148714055180540590529059517668920939103122491752486398,51427829309926207971293926690992770543521107034670845240710655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 42800232177296405024007759231708837456424905547963513149186197548095698683850747906991998068613746362485198303777830906259449982833541663806905863729275835836846894577938791535623581843854467252481137870227447925515624011884984515318427339166342687581278577309871511984364006424144589510345914767899766638683912123147531923123933007366768571826835464136603216033697641280355058623503783260074613429007012329323759361103140926106219882512480201977506917325015392221297157426713979504537897395889510100341902821940157701615445508110275576463974143209281814767166731111826138055899703321257627339134583541354525680558419337908917780311547639634166122286595171838420516785251300348679897374946197002578964630453060849714820927375574109739104270647433454544401861318715926400211770392597017659598295645031509200916597398122318263837872570233657711754606059076186902582364670654679204391966402401621339274493734230950343296835980588188763498967978993357233692519256138230703751615160267814083957664294103083701638214136029129614011082452122109123181255729946939781990464971814617074072519027109898769791350798162828817430403256062985299387308634476015797015172730293617693921264097768328019973838833621878891339206636322534106981197409300234397214794287265731349349135045701193739429607781497616703693155989242947955471249637486629868597978993601885018870500928873174321825965070126999977057085716740082236829814230211983550243165761090166237858089171441238550566727990534105061891374899753321721915404806854116970465323883714397256682817123532684625622209202430220695153439070239575638548597885049097309881771096099912847729390641536691173750680186782380855529620448586443886385632725152332243112088220403673710500889280582234882351808860370433735654958038222280192561778309790290436712066502704735473651248714469815848557937504614568782422195545496264270443277046776591177088734233492457760460479876951789647879336665831221859382023040893078200743899806562795764808019346776043237373113937586707042477063461712144576365099314133553255619948376666369274097032404592948265348609545491932668069561811240292061856300074141669842928264017156798784238512985482986156027418287325425538470772157219227239689342673841265619441521636752359006520875531625306660704541130820682084131074373289589724554545532060378559045530484807212520838172320578416006993308822279495047846336743510064157150272127444391265672723734277712426733423716159153150647777965919337321247804647279580836775107988806272330416830880265300187906069395049073878447547490784900851029536056539629664829679011500533089479381152568491332868019167958416245397076135559847744180364211306624303259052594051376143713306164734036369724350659740776170504651946911043650847210790696146535818195306598734295624825325494352280419930680524673783719112752576904650958237672807396651295808566414185360364523825934358976830950261440088188880538501588884353984676971948823908455277772018548203854611739548595100610353095717515271600109515450939483319231623398882858488226434313973890245912033854988039789489690041032804470493448668519252777209170129546115925014763567211995184683592475279709892295353296664112136505147663750157956744499828902969957707258990799033399291304957488112383876777469337256470066291107494063077433383563490705290430305397421760692577107950552297456476029145987291410674550193691205505109768702696061169646899340547648155344835693427410734666805482149656897760003958799094672229164841501328566)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [421299992220591012581586260745831087340923950565503556468270339585,421294165672377008425616042045696252184597697307242633970339190292,421294165672377008425214557846742537681807806948732844187354830358,2535609513438380704522493203991,3050406367162404153156858975769,3050387024349290319090063152667,262368634679266714182948380,3367345621852282959114673985053,23041778062448813709110373809427998,23041728506159402168703226862933536,391706724553847431879595555,238184952586128548187149860,421300193161385380657720449076843721151611137969478916588119692840,302259497323715728765457961,31288416254140858668586,5174388188365004046107196731675076593772893739,302267762492004611255801388,5040545601560716992998840440027482803316921902,3351078359224915504,3070166259093691409269766526518,36158464879360094443064,36158356792969037354554,26861197825991664899644,284125314881608709078586944,24014927624686742370886763183380034,3723878398533872664338930374212,34805427028982903952681496392341061,37783490022612004640328,459410703171492704633394762,421300192769042575126082080101413692564718448366722058717592720972,3070196483124643542324197758542,3723878398533818623342425708111,27585225986602111447124855753578065,307088411101201899805120082,2535609513438380711118757664346,12489468219446551586240681779738439122672031333,3723878398533818590357076350568,251485055405562098671294057,3050424500459348492647939053163,3882326258719940343936451810925,3050406367162404153155515979374,39881383658228796870685496806610441840,421299991901787042752297637356152149453921632509274274941354546801,421294165672377008425214508842758631077206778540529856362031519346,47815762257045511870067,308303831273890294772242036,302264220284781502705276533,151133585935835589569189494,372357417537512892522468983,309522645611279105838257784,459410703171527889005483643,372367600176287969400624764,2971186666095715317053902722685,3525789856442185959491767670398,3109852876490368361153159927423,3050430545678850488933465331328,4209143639198070324804252407425,2525696320241621097392370751106,421300393709842924395169171120957702827015504250309097558081705603,3451250038937906598164492730713810294193186199571755847730772336088710,1911606726310196707220949702283,3050430545678742395942117086860,4129922732009214690340228732557,23122858178429835316226752189699727,19797969280835568923860868998010512,33831970449157917228006705197618833,10385792185696870026159227760055954,33832327020622881016240913838642835,9817716325513814066968274091677332,23041778062452503310179474363815574,15091123008167146522075523541243543,10385792185695245956060604315506329,10385792185695836269885367168308891,85080409565416877166995646704291878556,85080734143368688774363780433075672733,85080409565427757499354152972433266334,80427868112026271033429461185101338271,85080734004719403193737504735049455264,85080734083962073113039159651401111201,57163132643667681455728475384666265250,70456386216586847059251190246918002339,169496854308714830139764693340192052900,696978714186309728532488657483610155030181,5575801602602520441315007444661238847437477542,1248192555934793988723529972610682611881254232887858855,9244375313765968602896380110397918853172734368122965005992,1198451699891823006217954694827,2416744297419774144188359546546,3451258267465789689449002936020888540854919726429295855703521426839219,421299991901787042752297637356152149741129767434253076283014420152,1897358344798378667827681182044955898877974844560930936502547779957617741167236793,305886274800611404637607610,2337514925536680037839022495421,231612230407364440821862196689243576323701692877838033469183764078386828187327,3451289536271081575068354737265506804858733167291479312516275120281281,421299991901772075878290076425588256369424786096471838893181671106,2505820363166608626792581732035,2060180080992452322434877003462,10385792179645156549684050672260807,631639182581701491216328069953291956655816,204719610611981313057817560680578193097,25232387252879811866067955029776074,231608917285971068427821365456788922694266816646399790876849211000974492997324,2505874764828293120124231489230,430393531643407235837728464,19797890041790804217986280237176531,3451261559479240609519667611055797265934238104506299461332656836220629,3070233967941727076852239111894,372367009952535204732901080,5709649635919088655512741982900857830319363802,231611125993132763942147699208822436641969652883265178859660036830461881652957,63079919600645620181841024996126413086758209056459001547593444,3451289533056715079005138683976962801577236688939460941406526000502502,1238086333625308026694462641905,2535609505025620470633995998962,28272990836142050517906095099820644374871906581279405222424962947982726900,696978714916476429529413804364936370362102,299849025319003227543574263,28272788598688209843095887654888275796081293664677660552486012271092209402,460619185008155899154175739,23041778062448813961316353404704508,3050356800170584100455439963901,2416745504574472111972686403326,64474454409112587928727811650118031104,11374746772795896296743286483094349904542635779,309522350535486500937537285,10385792183276066169276841876657928,2535609513880958484486842881801,3733781917667456036819493721866,696978715322243524299593896481140519769868,28272909938199691007554007078736343376996661540695951540013895244588160781,85080409416844729344488270072202434320,631635859755516942799583328910709858899729,309522645737434879845340946,20771713137712515982387503269484309,1383028513032432337971909395469508004845338,20771713137710154799146068446353181,28272572868101017215161521082130525973360254024505900383194165320799393566,32322569069099636365087,2258198499187486286597552510752,275666374063410497268651809,275668145167014355499390754,275666374730075200696227619,33832128924828120053757395245602596,1911606726310106615428599453477,2535609505025620475032310945575,1219687655697913801812775219844025464526633,9991784767847217667813165390466254338471368492,270826243782533878251755309,17663899846303076964073697593491385225784399663,309522350535486504961480496,170161873994442464408766289841082013490,3050424501049698372592063321908,20122061929921252018739046788339512,2535534550886916610472092866361,2505823989944067470680105850682,2535607095586705494845100037947,1897363773104633965023874052157750188682498008670229318576666574192264874067662653,85080734143383198392956350007671035710,279811905220486822755186775288039216960,2337458098201018029897830012739,28272963838339336659841060454233190554338091999627781258416960666099160912,151133585647605209121986419,309522350535453511024809855,3109849249712909506273472223104,615297653276973453119082750356626352838551,766329623133746296708895927319599478547889727436330905,30830500685095895032000235791357850,3723878398533368230394339825563,3763488853161210035821708482460,4278471909355921905637561997214,309522350535468915193943968,3451292827280122693623668495076723201919218770087364001735855383156655,6277859085543754749064965062552841038834303440417766873032,20771713134087657849712969605027791,18214418204863745520972500269645844957147953837162283293291375491663244251132693157880,13425729254676982751888948134834394016718428159]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 841355147874814596510155223733631818214645636903900682887850972235935285154766558194466959484050700830985716364697020292763656916813537005520383779085357627013718135541070627672733217792026893789994897963812040895362495400508476897991807817882053741544621159160495304432160639841105947444997411482769428113196709188625860315541857611572755097632493942031506651257849004368211168160643597430676517199758486264634560375390174292705578389355059298968709392567914761483806875580217679681772609023562311980082223545017780352382154522463945056794263879933177237535263243336486849318885469526158996924751278654187603952401512200357279233223964513066101895126274799551191203175781524571946366112140113510592630930412692681726680006185387363659665914172837708863050531078898078119199696525947833276566773686283690848709758895865484365733271049367443640001260006154298903530496448032388024151946918610604193793378486377946650868678468094753219207941497102277674642928817449481563043847774301936593037806525323350179037318834641131436242945145583398936536088613462200489939961248309249834443095156246380050350715084068255615604852144759820278128849041952320548154006778085899554938955210863646014694296284228988971821436464525093833570679875128071346880176288560333002066051414688526529002501184645609322141061176497039164035024241545497550948224567699591622932756897666278892441962407290164030697476586916309633727794881471398200606206483724236003979294626225761254626650342116059989112412268256357752586448180113610841350809230035312858363426749292430697938349981228500964431407381512665036067143609529096874944802027642293388223665558263773126463209320255933561107154457768332181150203311573437950370704794435578870275183490398363978908573677689747937698813590632046573099205776614343004879904255153693289987431659817288983892200622137592696179126394460914924095470932560312364390204426701481781243285088644640605974610319055623992012535459204373637834538503823510208974773653052716713050006851441408958026331040722131389024193750222832927915506296301822279536631254536318913143069552043352052921098389842064741337329707254460796417393810573784940484173168650416399292312135722122236873682878168674562974820901510859882040160275631048944234272699131991118717186001498515175052413253361538518215566097870332822585128851889769733994331741920882156472781383390414404031964339334977441069129526301793062396502699937450358848916871950458159899834660852757116302871209485891845708298642180219697503695737107788504196147203171783107442226113172496217873326002063451435885844994518573446005901765239882064933279601719617512601265465294806352180878120311561226929361892650675904059319465913874382293669927950514849803565889712801066688585882102931692589653168191254071482154314816176726156148415831648934877494917046259883808921096287267827988833923303048345446270754892405990341925069631723034801915120055588573027326910087730103957412453141143069649211316733907773016262143761553718869574742599656171297661095215860505805610568990265770093699861777569791189658924475434445475334784171608747548095852363179632631648010032175602981256895439322446633269699029081186058066256216389222316466501204501345548893425719964633674389621959864191880763692720522065391959961334614225533987510798572243790870933166887014097765327277704542563103134499105954724230398030287710427578619171437489679098894004355055029717198471246311626498194934206700272282187718906690327911066580723561991993080581604237593422112483280093654554585256661364180314951971323509582362650979760839533206865152060039837250521259353022986860785959349)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [93546096573943639734507175877298722153650519906322,10385792179645451697589230561957908,24015492190628864643013307981305878,615302305899477270910535196570884424833048,421299992245051070820867222044179773956540932463920735388299073562,421299991582920204235373627311580528572052953249966731940359739425,3050406366572054293003138373667,2525699946428766116524559079461,421296777829524127570778990633357965916216541650073400926060582950,229721881895328937474758695,28558900518836120726630940724336681,3367314186239072009213235206186,28272963838344358733566189385374439566343736124683675070758207747502544941,186099789826681371665669014852393801774,3050406367162404153156858845231,180784176036588914245854551786995980336,85080409377227021309897257387905947710,275661946304400851691804737,3050406367162458202950262364227,85080409446566170472139975737039689810,3723878398533872686337485445204,3070237586159788581946303748181,1916655063575693999298098441904903649040471,231608916935483533025499643219182600185125197488022797678901307366355782211672,231611126074020833475058729061303951159071275051816199901013483035550473427035,9024387428850178427128082408408835087739501991895963277412,3109815400085126236027799541861,3109815400085126236027799640166,3050387024349236269293706844264,4558194811560859754,28272909938199289150413367142988402993315273061725348644453011359227877486,309522350517454505678575728,34683914569881133914225,3050356800613450073412544403570,1499385806930815344430061308920893938931719815565926743139318042492937024628419096327355570293,473917517606792294112368758,80427462354844692869505417152080156821,35445518505226789173772000868450691403577003546798,25070177490018751505058565048178863,75109576449610175839352382375251351728,187009079901387588111615776359307127634535165351701780959999319922279853816959324242712786,170161874024146981903343140219064326358,1897351106909310352293943865803644228101748956611306884230265261185059451374049498,275661947511479904526178523,28272963858093627787991570433413566583120675530300858273057870497495029981,421300193161376399364649809651905092543466596851647891258167171295,3451289533056715078997830952750183873811580722913556247527914239596770,3723878398533530359980925163747,3525783811222792113366019250404,1897361963853428381211103832823409575738506365499549630312067609891958671872530666,696978715322243524299593896481138640722162,1110807936570092394320045566421036228024564,696978715322154330954464206320450073663734,9991724866846846210590173057831132246779533649,3451289533458449506252401485827758820520958818810624441546369938659720,28042221911050895464842,85080409565427757056632295203404028333,231612119925504644343097633361354856503744041155070310808810673049778416163270,231608916935483533025499643219182377417253267440297308349327724863879551064524,1897366486871459292626585470211940693171944323914543778936893338642401653666257389,3451289531047748200720069821853990940554337826627738231446701006035447,231612119925502998839226944990523937448927232400632154703646541086131254893055]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8267335419503005393525564347866007479275158889298131544430605029271935225377077691917495129141199486126372284730450920010206119719631100053578376354183901219238102080176754475793572074248036367030736798762466911185624116309771065074808870941124062618415946964291001274208051015280002990585811479573726851878214816653668976953563522878966387922738130031083727429820238279582227817063621302396162902875959265615149939968492746686399247346379137991949852196992718952368715885027262840475079622048693457392186922702344852461224517468794328872401985338896923230374441604398562986859653771323746429710359841439801904707935175905865142845283768882924914141348129378140382017430614282783176726526075167564245264422138165262500220383563872088317209056912903453215244669317610432195087369674314542120769015126836846393538985586871180872782058679956348843067907602671638008039220543237444258966017948987498276806482422356378298226907327505434752772996483184676734387075371570254820609041707273360060675788712747244652349474886535668013376869777494814921860105201085383270525773604752553668262609551405066050043459697638473439312477434690298866413690085308730623565643291015140782389715344800602608856444028351487665132861680849858207619752601914694133344042868469435743920681225703714848888026112544957336975845282741616342316856615636839734350549094913635458958489498427323880411970844574232785634907373337007855388339443039368988109970369618973589837796983730070082770624839331817072652467307527413094037255331752515738773163488166165110972439921421779212742961078474151439581423455367672334942298857412151174134080062373859106140892734791665523117820321199077859371593402171204848942491825710720955933842667134103932161763715348152780762014475480931611187702234355262667595096867208795006331080378277239585127086680985869123580629165593290149399425792939536879901513417990151329174004481190381627411827821743977061485359876516682207052609969051356082086934254814337507652658184658034117376038212733141594832810979638482459653437893944323612746915317917272780357715875784042558299875742414151341413565887626860892140528081122760652008634601634887107857952252846631685736414770220849955377309052940076057475148770235040988035965594545463089455934721977637602176450908657317648205583648444526400552830916918375304823770419213379839790215565916996365772804471990411404417379763776016434154000538063608601970947257146852763208230878962789536542729657575961825849487743419574846206125744673293578297841584696675905117890488914545211952714445260796054873335512216171048664965139503319281526339897807843299659449219220275084861872954382398987249160835034152744099186003968102328904486584607838375987207644731762365466945190325341864742191540808524097316103749478544406570007635044916291206591549401048597168162204868751698113872757067982735476114487157245412449959717090976480744897793302358831848249379692212712994983758477820014974145670522938379552926641953280054601957893987240813761428961506202895016533098837215471521266208276249960153820971596)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1393961414839543386097941599321532872497671,1393961414839523571803462895584387024263688,2822606057120726298712267987770,3451289533458449506252401485865881747461859550849271961742972994624318,231608916935483533025499643219182421958853968896954643567913297720485909502783,1536052454504836093982893304344086948832738558754732884279666196490070264389254085711661046592,3090490886482430106997287996609909537037227430310775643063881048478087748984412994,646734718537692028400938973793751749177635678449948974802886859587,640152700308407204232319097063522347157704734987414655349492423492,671417286897510119033263511532112007277322536950715693790823095109,651671232209655646527403881341423801217529706563112735430639786822,640152700308407204232319097063522347682650555503677676387199523655,646734718537692028400938973793751749702581498966211995840593959752,673062791454831325075418480714669357257359452300086252616464603977,207399332594188840439986448533326880173334258557719097779797140958376421006011141462367051,671417286897510119033263511534771112375347299111454307445231229772,370025925398350694775836094518665008274345170427073738477655963392446568799053,28272572868101017215026813378262613402087491339759380925555063881143098190,646734718537692028400938973796410854800602634792213623376507214671,231608916935483533025499643219182600386593628949398391173742180566167143455568,673062791454831325075418480714669357732742935528669461236112628561,231608916935483533025499643219182109770183973287637216612605679914118151281491,28272572868101017215026811916404017125420835435539890540334740324097334100,231608916935483533025499643219182600451935819577737300125883350154874953341781,1897340247535481102544893175355206279085315781059972321649379242198419414194527062,85859938178012291946160112987967179100517522277777991695211445570683201254390597130095476270407228247,2934918790372024816207898706659597690561353060075702058451386447836738239647882072,28272707718845998728748038031977195249561729024397305646212881568003267417,127329320197767078188434524198891322753061904511252159827375398260424968007769763089390435,24015492194255641885658020816919396,10385792183279755500077183667575653,231608916935483533025499643219182421958853967355372662983396269871158658276199,24015492194255642137883793501068136,28272923398424960339644899847748937134083833258130597840571754496033463148,33102090922442304257551995165154158,61151384419650298246720495578549459824,28272990798286003810480855121337409766723944342876129384226560862468348785,1279385921486690847113069147604505300491207692053466604547637946057982991180241422987496201074,631625222361400860412625312357990850501492,673062791454831325075418480714669357257371542591300073636237613949,3451269786198558181449589247407747271498359595230941264199111630822270,307100217071630415029640063,1043086765021202572999784497614064052734628188719915529873738638437038039050902432799337126790,1709784646780773366659653855012436197448583,31732093114755835894664,411052931922660649335397257,85080409377196797426483078911920741258,4040782583748739252703300098956,10385792160306032874743317551553422,3367314185206000234111855008655,28558900518836120564490359022721937,79750578218625104073432476870603167870796706776426184186207123,64474454409112587928980013229250780054,3451289536270885445582005099579345585242624350274897798054172467043224,3070215825937757376390993779610,274490611761449387114373338842778409886,274490611761449387114373297056504290209,231610242556120401215123442457781101360659860138339082953422720469767002430370,309522645611279106643565480,3451241805188112453006933600405637162299337714738983100155137276189640,127330230986873615808685249247548119508800948985749145248218473547722736521715455355689934,37192671561571064388559,231611567785778794320856566207902398268466077972259460042540504829141424446451,10385831793732464285973217432345592,83086648671658894245569278919528193018,1043089252244616903531523734246625735280902689638083997639919662709492861111767050268714114047]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13876482921037843466547398232886264968636548524029869104182816375367452399550405670872810488238797946813908511703198172463599556288404271324975396177160683071348642157440586933316151414573181597283269647969981968279061170756151867190807821728040250631157167505335122500450462316521222709736119305787834497026371626718063715208097606806310264488404757309035492882707048324419518908050623720157069744289037525106870805575207768478461724926471848932579081972490312485433561373240985752557385886727033527124727132322866016976022281926474022923101982101023552212605005286276222553024105686387305712462009477735607806024840982404391875334318268038971663826477660253652245558366587780138411578008593867781696752848577523358897220718442653289352283324819668148954363419570926720127117384912744534173244419154150281044687218908555067019164433348890458548264901043800007526519607168925705678278159360424720868083576271350658017309126409013351585195585377087319267065282108409417926934944508027101638486499584077570050983635666615437255610064270219988155904687310030790336864893881866321545248711215106527203035125141683545463995327804690736083895935004802545094056324910560924595216090040609888855866565937072396919053913601359480876180469828163860904207260613470530627308675702384973801781443173826060301969875073174025069603091734971145850286130252744196478679447083323661856524714897505072497429041838312593721056845492656871321574525490863161913868628991434268329807195354803445937904561570546628637867967656769634692338075059075374128475202693998350760992393466043122044696458263920987899397788502372169440514717394272842670094192891081550059586221268680726247660038980405320029405998771709060629535401340764561351558306463608850272895420018889204664853561885954125392508348440907078407932703020606343583472439704199652273047297449825003317372378933812588244422536060789086815228118058352787331624113359966711096623157727553332773816488857583024957830044288942875377347671289245344084005479153506274730932584983359962791026166393659443070980254569804858474129924317128597170023468768815947855521982352956127197353163169679945737294896567409829646426632608938767595335048904407289560339373096356646227733447410608299743509397442994636688115558014880440660730062217895436091317579538866717790422083541621376955182113731614182320848570244647648318287662281365607622699925803838813756620791906139311484081352504511668677863396636521130914330600200098076720228142314736289517758684888208379006924624532080410427813534778880144742233686607601285003189718480699036463677901943313006584945821889803785381206112723685132781895353383167901739560299153242553808681514407603911437268365989059357200234981023827737066588436796429329663269676092693489074798356798017244406907740666925281332300125424809948784423495155860522408563921663127466575815213291241786029337299754196099804211019476959888002735538320816623585944666729158942345954324974843037479038933971424842903820069371228177602378920608663017318826219073685711235436808404618457057632765600299523506233227241437)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28272734687026416163946517053692641418176333457728536316906224375183612931,231612340619558943215459165153996551474414197864283565006780055444018550447194,369129250512975664728572571037768951002686141163617825492775043158834441788522,231612340619558943215459165152169451371295927284517978377909864509561906306161,75109576449606548619117637523169549426,308310915688428876219194660,3451241805188112467992443002858501733548095657265904978135374080417061,1897363771226941033448367852209497100191668179754445583625965234804110493219724582,754330691791814218251819495084514460463514874708663593,85080734133488140559410610212701117747,112906711155224912099422375519158583611733046336822,1897368297006331097726947124973398563953180254754107618741224390414731486411267383,30587141479201287606885084151323961,3763492480381300654490329718074,15543241078218588559817886429339740137042864204317775759691131714460123516634498243901,11062498240358156778966792609004022008005107009,10385831759876343176705040727317828,28558900509164714169729298610036038,15543011307810661192051056102589851444044656621240495484561535956721664560569737190762,2535602251470738818253036756337,1897368297116759039276601241982772765260632998931484111824425466658626807228439923,15543241081838416901670002389062299270516773163644057906519971789961191202836733402564,10385831793732464285971018409090501,10385831787687244820025515302493640,51428270743471957304855355501654072216839092132562220805430756,51428270743471957304855361484316204920964580918338768350387706,15543241089980490049745683624528729354092173008634077870867286563454419331500942827004,2535609513289851920633771630077,20771713129247969624139383727398399]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 20598740684990303299568381188201483337188353172993266704573040210337014724154988898366113198349262841404668389472341662131521209409771352980862976533177522057831246550826784825899958933345121520795957777035947468762938564194639557655702583900499441319858197283679232110870969383254107990256176367218292442536176888428003175585150989306202637556894800880446037180426228302250100121827784883874933819511470135874890519633778168954960637903008936640393037718159552560862255614068121678125200763101055973818730341114358933369751027465518651404671962813320239166192538044074792444014006840160028846386270921776837253821572889039825284081998487958234106967030833850054583572016313462495154847845940069477786820250159028081003881635038511207684357580499753334366797203000353736626020410351032554345231386650478222289691115711736226458868407684208536527089439372857180414977685688018429060879466925331771797537424832911344362833659613800033740622826785589007114211873959990019033781754141330098090770402075388847444670024644872175105565092996190305468689474078024200820839180545142014150000853509166569004430263717126606182012138257787283980723124167337892366018599294954508553571260431877315688452845845667700024532175424109791107969560710619724007699460470987885747594924632244522720055138223765377653454660406285237375474254960454913833582107130332936967134261356280386749215192762045501475387352995189705411727203073979436823663154919888247982258187901499203309204310095745764912007660776297914745155355969933041588722645247138008526975695535887972082690000297711058423534841594978445694647306620485847528929406177702235414381616495393007330382408121522431344044708801045766313987928331895410302691662743442256873612477550070536278132321068416469958239199277260947374519913177871635168726057267109309824288011551130992518824382234537809741375508319248736724142025005280394286010457623878881538065356985464754663202858764287432936908637037781504045093106071750547589691821584213944378620139165975617982070899640521973310577068681570168168541849110368815039733023382795703287877704898014888289714617179821521526540782983502855665689677605994605123347313105345051002149715915640823712295511728726079297764907064382113838469124626852150958227226417338238109726001038118680815153757586460590070307718240427155757598235342376871237263149670784611925639653972729841957472971218604303308813560183768443439877818124479492129926375589199810809898642370324260308017373446451928087805034847624980628723577112764831962636252803655660700867363006595724951275673111820585051328106507154244240572008379627941994068876542968339372112122915141206476462786167429025695108205927949004361802428190612975816510951849520379736651110100496790859749665262125619707789531757954296103155119322017034611127581121590998797057194458326702228991095171108620085420550909206932563163650701916790232733814)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [29856974723800044570495393638948486,374784271350003903954624135,85080734054256347578266549797810118284,671417286897510119033263511534771274713857129346265594337336139405,1499385806930815344430061308920893938931707841482699815277403594527392655490519483545148399249,24016680558663735917603404225486482,26861197685253102411656,231612340835309280479997432068918634511780338532022718741186469660545277403020,615299647443525319996192575471843457671055,3763488853161210035821440049040,85080734133499023252970383310095785874,421294165672377008425214557846743267848553538408868106288401129363,85080734054256347578266549795394035612,231608916935486825241191057566669945244121051806820439645123269662362848632737,1897340247535481102545294934398175225103107493057155330666333237705810833482620834,1043079802070934015812416087998957705125222021505644044713776284988616694221948179141238890409,231610684362246405128691774559152026809208164230311025861020467268165225586623,127329805983600136880246395938906237979312577507052275566580967522492116906484335186452479]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17470378698451956346987511211250718596783475155319750255699221344424695554058589748527755217821637040991265596064363046684847870871847508750120111765902599697707115259834501536942615150253817870103121605693214626231473949137984114782551839831958057963291060737329420898112952961343295233551484289902238986196050016489485163579244132598396916469345655384788607449578408908718387424844022858642380095553857471941863492610879502067931209706333578295354157149797573271353944594539952428022598473536934780552421410820787123629608569712703021224762998778577026320984714378705413672887067123961064906820512779410262562824751563709759658928475140868608186244597698729972287878524919803782122724415736910884604194225041840013957677548624013678394061919584709596207034092859993018564952016200343109175422588487390925575342661119874190947466229073476594137904896585900509588550106850955263457225964261638677379343639665770611048876741436007385701123315972221782648729040899504177582402601121060787057067645632879622603981319185773204242729577739697644259811089147056235549290395469574223834745780771403688708515973227162978711490705344535936809189258492061483290324260554966054522380321430887297502882332873043691709467064300931420022760710264950885718325143582114236626557866573298505795563899720921781070990336681937034342619250505089443306455300457145367708425769950045287147491516375307524185857283288928115073118115057797250406845009330968261994037186150790981442058319773312279372357627792038220100084415051531100247463024504086184666933157775550700090506796462390216224838288630216884893887441913051851890110990973182561085452805560230829070868072261118329498384871933903337646293731150170614987047217380193474221848699063339194110067019367377031671654986111732968066438949119921308699965791414000154222811090365461697403812478195103368977977431066202769839291102014589672218168884293657499535828141485170261851492015532416510324775065178324228078419939420606625276970799094361984922047276202168443413713261906427065232403380765065881714838765511197650870403112071547603770027504281219435039541522452212109360458399884142640992252200017450374414823392963763203897501064519010646644513064976390448376879916059093056878823649058276576408885079748497241906946054099750080496461099069816575072700287345347533444582164556143869943610663229968288626221161312916076633131620535156230180252191444501225500768630845443586560160845404580098056407782385464855970500411763721359048206616420333520684633998915297330911425442974533300367151293369500393179244856681813482421406323323169678651530012074371836666256790835756562324915244740670297281519394174804549775672996200450680181602928467411586308376885610415533411745554400552267521140619822702403197137397929466282095536299642001495013803075719562678740665897770071669038827277783032)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [92082409278439760874692137820824858097656070447179,28272572868101419096840053354089376144209519406432250852227085661293682811,2466209908982101217058854051964,28272788618438281876061007636615237647608418485145388456184245106598912132,10385831793732464303987615941828741,3525793483219698919139366248583,75109576449610175839352366977792909448,30830530399284500387288126004830346,28558900523671824005078462306885771,275662536672268804435386508,28272572868101017215026811916404120576577778141981385766321506302996652187,162183666145628870042725544627421126815,1393966071762472626119487303478420899209377,374793864665728548914569390,459410260377588336681722043,28485213949601381163197,15543241089980048176168797379904739786077970195183261323895079546028400429365510185164,187009079901387588111615776359307127634535165039387887719437547375397723495649553533771981,2416720116099134412839306043598,231612340619558943215459165151073057534345398680737833452616416099678295072977,3451258266460693204192876137825868405698488329253924935371320944664788,3090490886482430106997287996609909537037227430309639828129704660612822485677842645,3451289531047576561219492842339997671453861953074147374375639926612183,3451289534462785783914270408079608055175086177425648832857218516689112,3451289532052378717525784994766664916663342273642344342183029263737049,3451289533257582250720027701423136485919214225533996587520123890213082,51428221709600960793562893315614840656212475787269108671619291,372356974671531139325010141,374784861591768865961189598,3451261558474904316888002570030840016867218293305594934017657351872735,3451251684442978912703342175784685017210605075592263974585863202840800,2812717047605735539791866274017,1267796893239991584389442707682,15416433952269241792575318232867043,32209664899880449968965264942964969,9817805463237877547547047186702570,10385792168770284481455795869622507,33507134947786305012361049418703084,10385831803404314033122381105373421,71786750255154611560057517348058439918,696978715322154376892464543856469834506479,28272707718851020802488140779526533023736669103321020123196270428816318705,1238057313207405113260661678322,10385792179651207171816620146729204,9817855000189346382991518945812726,4152253080906870905387143932120080029852799749075009342373221625962746,309522645611285702908027131,927964761955897027615431705647059577983254320375210240,1911609144309572040646061498627,307094018911567440793739524,10170359503506874167961362448729126405728936203,28272707718848208391182492157069587063584224856953645112059689614317625627,28272788598688209843095887654888357473154194049318546692763532684440805661,11330020031901949560906522342714686755113836834,37192960029470453768484,2535609513289851920633771630887,3525783811222792113367361429800,231612230407369377335534160307370041231249364929352981676780664817976874017086,3451292825472219278188497918458599795015322413831766055994784584999249,18174841629344269718895315515253075,3451241805188112453025935218195127089376948208932065019584984854208920,3451258266460962938376769062169520789500864651727075539071064335098266,24096572315075318250262714628317600,309522350535431527503634897,139266049206048070464699077245198679842523524042641226524951782382005047842359194702455250,85080409377227024261376313574648881619,231612119763675845917295361611132854765554521515807338153374009886616564179418,231611567623968102672290452533416873044495241246944189799191779769162373439963,3109852884902137712962876285404,3451287888154882133020780090252415854789163567176414969209699831816669,309522645665322302977319391,231612009335734297268372848357792058774124198117918408703931310170712696594931,64474454409112587928980013229250322932,231610021632827562413982843277376704525302131688493716243887664056384529146358,75109576439703028304798551132989202935,231612119763716986745374223443160442650617551301756231458343928789909048828415]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14460151819289309829499388146636981383175854314591747504314900822165094874158026836960747438179340539011325085429612844431224786954696968670511461483643930693218753988257541294355486992037385202038729655186356430180401389747183500206119718348858770837268880025719569330153617825149565748872236777073420553907328149411741835376939458677271953817603518850490468453871517471226841869028933780871513983031443591049149571869236683150225289623792042801546139856747689436030565752277000997118500725217804379638398021321907842216790615622863064136330933462512682597659926555880053745262937734664762245882598923033193258419461069620120042695475191679726563228777474693362125160555322371779935667405935870911782455071533182924875776570483170863940770212234567316744172047920337419681588041855590244340189430330825293452897649470071394701184699343861287708641062970034281756804954948506088007694004399681256641476915005495880120363912018128230076494593807799395634733696009753072553311822538459573790781988979431651083156087444015128906275971362261464129498159422197507473072483442512303843281777890250715444521296199821807221549319154470774224451751872271549946084959777368152901011782639022153296986418951735139895539241410172807241520095129920540711530574757579922962696362569025552606227433857715739686585332214619130177913096570714285830834084840515441270496510155561784144914347275069346983221104262824501554273972978468858854150363906897560920442225951928498639051720692758633290641002332276157058440607456829673020557090447525757559441357762376319475452135343249594155131163978122608332160081584618316946770839603651340530239559181438008750243121190353144903855845727692880556496167496009464136645094622365545602905506829541107745233750871137385277648255854883640934363425217398857924128261147803309812483194256624355247330676574705132207814605390831536417260362704056033100887681666082151487428977911331815705990498416116630216472156525372707685361717242345098643785537469169590560784085713065975257412943148133042861461836863765678725894295747472763076986362086879282240551697192637821736857215540347923623990802813957824437391013585978043115436941258924531126850424490093403723992763634006348710405182263700816452645580196840803041722155296076675431637554570980391438104651604042077228410658870680404370160707965427081751027672022193578752959292975569032357251772371732999262107225306418849018505443504023861696724063468637736391143634073955944850055986226365096873940458326743322353986141771502623660437284366619198929405786699184375501072433072353203958616348713782607313780054600070859386181513139913661615957548659246033449043467367231412346558663662475390511042307865990190494932598271517707000141675320464513876632078497957779157427069375705945334676547673944395846827171302145177239083437532293861195305655968402716996399409127028444268528452842350224123792948780541463948934345041185867722512066520705710636042712334174611077754738519218162595888133130263276896870482450132404810290309664196870760572924411433633132752097316388173029433926341808889548814742120938553863583494032307829349405998299739774590203073715483594305499195357512151133315772726239386490096543621771537689736063766829720385386714201421566326280453885)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28272963838344358463832006223647016612950091508812513870750150315433959936,85080409486188720408187519901994623645,421300393562723348452914338061897082187022139188844921737383420608,421294165672377008426017482689834849777459497570212410719659271005,3723878398533872721526152504159,51427829309925112335709549459408073804392762528014644865311584,220050178064550389114774369,220049882916645209225077602,180784176036588914836150370941794526052,147559724025512351499067132704340124520,1633476332651858685976300285975516305859434,28559841361732000181847616044049259,24340010752750362258767647353643885,24340010752750362510993420037792624,3451289536271081575068354648057078169470809402899111864101329416659826,309522350535486475164623732,1638876983078026202164500237762958199792504,421294165672377008425214508844752310752180155440053338013929317241,309522645340992756230628219,37783526007417282208637,15543085442792936682025162058668633069553818405840865509131402992167090031537844822911,77104392404992857814493172601720218497,28272990798286003810480855121203605295532760604026915074590670693432468357,309522350535479910310224774,4558181610442859400,421299992073447495416526957864537078289102724525306452243551003533,231612340929657575283638416242592358894282811315037033751959121027163491312526,277149067753019218712570960580185465745,24340010715273661994849125444526995,25070088303933818263084100803044244,658861768609031681524655420279257180611479,75109576449606548619117630926098932635,14006555826428095419675884380261923514299491228,167500902310491265783078101437230523296,3723878398533872699523302990753,1219695636015044104262536824397150659978155,1393961414839523571803462877554592935617499,3451268139488306865612290973491658796529077061211793735089163831518172,85858135808565013868955750049186671997943590275329757054691870754744493986165914765147903717758149598,421294165672377009887608246768309812590401169519876225543839851493,254552824928484835169135090179244934601989644133672981524899455059887940397500738424726664087461458183829269966627235754905117681,7578561653284702168940064837679460139171259068198272457899689187682376048057139069012477787145538014430929919]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 44618241188612112688556998198140060331080333932316173146183779431276158328800537777722348772604729240898524636931179871236538005105808885694311826773428761190944810262310180450449908252795615910765259749745123509471381220726431789325666330778803183990015576692410167752406775955372812189338412735625064135572954150851859259433771718552300422155847430392957880281067675912429358799021436227463354935768201808882785988292767126808331110550148208092078889134628650459231950994698924249102027579606681491789419749918666422441816696247081480891422514282382089283002066400048793444099825414443646257655425964009387314826463729561382573894306433951766614729579787342415120941277783852069317832126912086868000064994720751770897839742061832232132770573493215393360084413320170690858892402983520232049284520792277015652472197017907819370238176494316052549725951858386603682505510382045293416233495337383707529088393501790524063217801688105920926126202731309105899905183338332187488154210186309689007570306155482807434559239211427769513743124728934458045871898403198596767281115033442947685310645275300617060084416619548593484321341863717693499218968806577293451603956902585079110563904376880304164983073135643500610638660357515563354812179504280911662642528399484748789173853553128730849016350302632743551628280755572911595274662878079368747859180624924356866686288302281362010504256238692147474194748497944083338269256244502760407184838023720178566462213929619459034144274856474892702811828272078683698971260879740648310809412553351074270329893386618798497424809204000280183029820975114845720486996280619888477343520980296295753161165000807510643673481293727832372032264694732514264413316780606851113744958859356954956280781845520912886478202463251104339934283177334089193272211207961513913683854440240788157265901029675264510634860238766001433904166544477455129175886351600103594214005099188721953487435171706995947465169728779632250237654617245398259643245976228396432912656587860740025354374699886431946120653516112106874682751972823526816111613269036869612251281641176211795437661015000111590940051388843479318391993922408776357310758178276658417195127383814809849782681746894870593094347042109717771938047902625685216573085834360038787959168357695863333169327482776570904680523016368533536750192951662813431959685467608909825102739420779565701176459598688480488849013289826371150621439984881839549666305962171065281487036616751403935761685667249126687459349894637211301293666536575236168301561188183606576439496818703977454437647437340138718064086632951144068693500143092749995470863867450553511231877925851992951863475626869031312324340762392046132495073729870548073841694533123063088918278916208567873601864593697286840993796524679928862176893611959000621204616614571409353896514576570220831342604048386636001448072037856870997819469833069583604325305539899602294635835722448354761144346521738103045935025773225971338848152655958629824515286166705736448810597310111070443541301495995648816655584706150385073916633973596)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [421300394028616965960419006103231575191827309328477989910101271598,3451241805188112453025934995138672449148719057381641997872500870915265,167502525319324692124102191981284435140,3723878398533818643129607955659,24339961177120203982164851285927117,1350402616338675437877422097699664854394065,29856974723799454148540266781779155,231611788655141869974546824113593086302886927484937331234690854435195699766486,421299992220599992047646032706385254579531420047624453517531325656,421300394028679827339475737659661165165727475536821067064105936090,9219876341950002712525980674395161955936046458482236531937,80427868191254431186042182980697105636,4192877697313369798442044583406053809145455849,127328348633584936485282251591612397833089689366549619899751759701734919428523636648256747,34015257238789086456931483092106145127603150957511355853915773056523117814,18734890971280683338805466044229316022637602042,20284727257128865654763462301918461,3451292827882945163527572499196832144086622868981578937974821590312191,5040556489928517803299104330308685209525003524,3451241805188112453006202804963697924085942655690172205090733258122506,249904681042742823795219638687345452328,6277772272711649689867850048271162480502331868950792414554,1897340247535481102544893077251542035579185776681208069274294417728585268681975158,22717259503954093588206726867985783,369129250512975664728572571037768951002686141407165197061623616921388545123705,1897366487313076699007846525383450241634166930938484197937700438299859153054508410,33832327020622881016240913838122363,3723869934872201469844639753643,421294165672377008426017477245316978745332426916956848270515021236,9492781785312724356031474748302787,127328348633584936485983285907609031051238443493415927216304779699441816821135380524639743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 25102063872128393233926053950127153121436639790319683500408641158939378227287171560709214562802784633976907903222169210283491601465179665257862460122631670295783892320605126432206705817526041501175537554641388598052024765181072315782270540200783192327112165736434874312256799336015789817209970178299387937084133298723713711910857498871988765726740359490749319690896363113966022718310784225018919021050058433723897014292800310663744663568495194114541680836105583837822464525827706549288612445251540736175395240470031247344554047237045475367964683835773927130306310666644151634267844136968994961667126816229564494383854038645485481881689862565682213996719932673634196757648554402507126091997994069600217484044252300127661110475988207980596367254651606790391962020862629542736019704492916265465481288514309524887868298630077305436723590179156463993789336574884736582214038478279080595896868969731329231148346105102224030490148216809783310975352430117439100897785219271132344241633850656202152397581771280481756194225087983804612518379899305451877289068892025097165832561858448950017358676819360937093801070407886547244990546055099080234036205345193495185956481747850584176873700211729290633104080325487024724897276786649348171401586713961133094681356627570289890165173368886534353596243147764223841267031227689333434118647885474436251101926992182667154025234449541615584076698475774799484819776731098718929346832682158283549570821355349938935186911634362266965941931001820227004251841530615419662876937793994722962309942907269510550229905970568038377356682096443800406200923698858530215809032455452074513863865854504690251833199139170548597253231580913034272553693914592306492938743396558322882451596666961552589750764128992122453129821054270104472737080770885398267373495368657913504517811533239702085681360482506437022226822931551462143688935064405019084540362544800870883432314468949264025494544221518155230942584481769949861772988596310019713675740730851896451105697462012085319419183962531744974123130776032832117777910745087020384401102340187655005723397682326809287188594950555636432240316016303458098114687476353017234491482263033722491416777082215646493671853066265013408618853605773087834387181715366228100086944429876711711235490542448175324697599510384792865988128801245419773472980258082237792195412032574830594597221707904901227106423072717018699472975644013318835647223730535977688597834952300157922906706182860969520451802907394919811282046276178231908959646962785911189286975602425664576502047774680276164272096234299139057612678463325402745025042795296133876446802996316381477118894188334949668584436293893062132924153808865056820075336740526627230593937476179682661030450387021422300657128009776337781494212875355372635593703188151375479921711131114380898543995637637247774451687543996707148449608983538009268407088705040910070785171840532550667982895083773624329045915108634363637704193728832420521183117)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [231612009335734297268274601006013517180975721356143610117234488474813115541002,421300394028643904358598300195520260968683704307252587206263350800,34156647478486546852604745595627036,3451289532052378717525784994766661592619500038722142640472369648281196,51427510458053834036379083918367608703975379171196005865727621,421294165672377008426017455461263726702724494309282470442346391175,421294165672377008426017455461263726435323400012869753499072505480,3050430545678778431340501313211,3451289533458449506252401485865878423418017315929070260032313379170000,3451289531047282307107677483686424321624542504192032036783442159904466,3050406367162404157555710797535,85080409535713575534448354480558089954,372367009952535209028396772,51427510458053834036379083918367608703975379639596758613272293,28272734678792665879387839277087836550229536042467305963072837366343182055,28272721198819332353125760741303787366229784265030634618642552035914721000,30107896884559181424361,28272572868101017215188462403669961101126155296020971076128542374883141354,217631442927400348351375083,34535439787401395218156,3451250038937906598162665764426048927306360946828499073096484494681837,421294165672377008426017504472559360572402441002224029623999440622,28272990798286003810480855121426699870440580910247174795155939389351044847,3451289531047576561219492842339994347410019718153945672664980311156464,3451241805188112467992443047530790804107182193404747707709875039414001,3451241805188112467992443047509010738376600262296248968644706427643634,3451241805188112453025934995062439228125867686404665673336853562828531,3451289533257582250720027701423133161875371990613794885809464274757364,42959920504229657125446946421807328735010222542768634144896656800236054264,45168479335202637537426068297735976879794577413863157842548664551851828985,33647816052534278268669,15543011307810661192136630776755419274905491926465032611803154319429842468881263896321,231610242556120401215049867703850430789813698841421338940154099115862508087042,5351970707595074376249828512228855956167476134180474075190119616915203,28272963838344358463832006223646989382382935920346221530372451144580376324,3451292826476555555854386193187885912730731812491851820395359019902730,187012236975507697628212427679798873862900443795735106261059164526119547937075915165312787,3763492480381300654498920670996,1897340247535481102555741061615651766956236804774035095245760719408484483212650262,45058051393653988516827112203939544472555359670367675664339647455363507991,43291204328875604187243814703196625956727875773492056706218041254070888216,45058051393653988516827112203939544472555359670372511957985973924805912345,43732916095070200269639639078382355585684746747715797739394769273836447514,25317301342064067436521793714355596404681794249667248241922534931437328385973379049244,45058051393653988516827112203939544472555684268162798183871697861577975581,43401632270424253207842770796993058363967418114841904967964877474365351710,1897340247535481102555741061615651766956236807432815644983332149075050556565890847,1897340247535481102555741061615651766956236807433789339333491547038214140862572320,15543011307810661192136630776755419276367350413867960042719554416794323665811055486753,1531978382552167121810357140963175557554459083834569990214283624804660526640060318080559097635,231608916935483533026823860060504366083525000826156848235075734184967459186469,34015257238789086456931502824296303748633585314898683953322279802694969127,703349848543764593614485904622919777609869643891400055456357304250616805701953691690089387883178419267368,12549966909867353061870445698770334167486128814772797359835384205063606172676428530200076074919722,1043073832006327799693175024215494195239745926365987144750317455981768527260086801309908248363,15543011307810661192136630776755419274905491899268366611896755357128582988132298401581,24771844671097214119579373585179137410114134037678208243148641569081633584563704735534,3109777922941762106782305396527,43732916095070200269639639078382355585684746747719424516439264403456436017,3109834742898240070094595467059,231612341010562097852935166371094743553680531922202346346149460898094840194889,3451289531047282307109504450001415589917064158748609026396036879263638,28272572899366608287709565276833166417667152699984485987517326376032970662,28272572899366608287694598769093071854347981634039697708528056183766820817,231608916935483533026823860060504366083524997093886472034311243770811135076327,1897340249633679401720169702308677889099923088267075030766425333655826356899686398,10571168521753466017477039531894073404465063935]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 24212557542750813670732448385554004851617633590075964259333508626099354589465170553779391815570511226416628698428622381254841497359901554314140900819507920811660011909507162881701757433974119062335975529773662789193279821872834930553871910631974610694391998315286912998497251072984054524918775164787010149069369384938568401614247112332295520307176729603037178950917946291862934985440950186194343277309106899563986217370091255897722794427567171962411035967640176383626325071645571396381665349316531820131119555272382613840613079479126217667099051978730850252886119493594360773143256908691139680043579603544415446796396063279622403171806170434435459489392300422031531698272660194781547346336787935610632414197081691579439741052835120414634336411545074450096860497754153330926331258087210430357955872443862597246825683033338182504405819205331700748887009099098364253202049916588571200350625988333998421778796691427555474320664969176267458439032764136519970267054445532809177039619980642711452647668065253968384993548900582726641489929170813046171894613172456318618889643190005648974497343751205467188086199170379035461075366880938955750902567641652517230205228351105804037182972107687663822787193322449412182527407864541967805441477229625416532924843244584230274637603166924416963496828714334029096790951397247134575287280048221678899101643328112394055975014384617675253370906506004121894269510963596731812130842493817387111432336620626123531718581504007512365675060278517372625704966853014539936553006200074563197039672247101761081434056837829274407585266319662293577925602447040205080154912026074892416493896379704922423919822646283955385884988993655099822021563067617124297479049604375155009702366918477276154781955171846494784922773873681152594024484590207019790457467952610796880779465047424610562064335891841706038291492641696376569446093339085747673461237961394247849343400759823013116025636417781175649942588755244839120889443008900498239868108890939510923228770934681682797754768959885609612435652706862776857727186643296569151829614134361707733710863307893615579591789269723278272518279618107531031633725913196479432455383457944215637028136005965789706155178315442678758100109585123586976177706236979097960678495322105598596732501045463603693449157131902721427889650794664867546038441674233215209166270237411538748086319223842126901377705160101458728370117794055120444614360076631759314198934138723620053909849038514240654088601075804307207378302112286654171637121995706281288228373147448223216229611980908135997935310231470002943260480051280037711473478321125931174799571157017507170446084402777235825968370397905812412775972048817546750892597773237802839324962495915826621448354703510979218281590082666772160187572757634075060058206870500381314832410960598290405098187416148774804450769670784979866077448777896055429516168853446384456098889770879404510473025238091920825774565690780477612153487770991302753583135980195458370969119545348024396739927158528141921462315187183615410040627997031868933573073842776711520781714575134215306963377955137087954377115634195920359454565614989277254962935697279987718942366893885)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3451241809004712925743969576267187019948183821301563567902430818379795,1328616569487780441114256151419234424530969,37783526058001260554267,295012731564574978445977632,421294165672377008426017455461263726702724494309282470442346391596,224887061952652819706456109,3070215825937757376390993586223,421294165672377008426017455461263726702724494309282470442346391611,37783489987423336540220,51428221664703630896170969241948859142811190331109368059045949,454573966659204268369422398,51428270755449695356274205237526843894511928671262855385753663,379611415068972046080714816,2971192714266678324347779590209,9168649467737186072363105460234308,9817854989305323973027599137679429,30505942491965964551548546917378119,3451241805188112453025934995122318954844897834512980252804704667347018,33507134947786305012396238086383691,34015257238789086456931502824296303748633909912690177924760256824401111119,22828642208924279495631399863256698469592339330534070588508198794249461647281167837265,85858135808565013868955798904165011915267290514086920832074866241530371789789269004975730744516913235,1328619227943772016990631273301268638378072,3050356800170584100454366062682,28272990846015881085563374070363578928949058659433908175702010164608411963,7870416797987819178001300456384829,309522350427382513131170175,309522645683327904588474759,3451251684442978873792322583486726388786870338998210046577261834840458,270826244305052593585826187,162183341597361023010535305821434587533,3451291182377750171508797976361730426993492829024618102097132657748367,5761841959270519550889868530670958818180052122757545466478364559638449158560266842257856160824923513441462674,3451258266461306250303728033265148258323214039341214677221934371875219,28272963859738128009026127832855334196903870507860717601674583962704325013,231608916935483533026823860061601830525025114759021071205683535555967012579735,3451241805188112453025934995138672449067589418967035316167912551360923,9817805417297810922429209673673194,3451289531047282307107677483686424323733962630245373164094824406329840,28272707718852025555637515568982534815926265163522763480315085397563451889,231612119898526596925635837603061588227336766273532823290369453598209712499186,3451289531047895320291992947222532883591666982464138370402394500409844,3109815400085126236027799710197,3451289531047772720648723676113864215829494957729448871272619812235766,34805427035030336991898036299475447,189001529921146844196833956672386157223302268398946279190637539623465718849239095320685050,32174923050122514115070,15543129920527460813306571491928100465229162119741348272567638542838422791453265537535]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 193015149387181637676442288282902397265526447119160886044359248814121900321635461371599376353080140935504171585627510733087547397169931632716300517805783767653789076414724302476895939694506859245832486911980230011368077050335487282606180207792810771478107438072714519713693170699566575393287476312958895998200973993058507335426776924519622436717360716271562176327775558496377088735483942438402777256574777909898677403989996379354116959386785575406465827786514086631506495806270909523352761389992901672730651451138291813691497670040642693061233986390046026070768175613833092390438829233367976816021854481813800539463695755955780951931809573997182127662964038831336150695179680944054707442025156171558878319590809930412683085618262281303360855825404157188138858286770241569174084537514946368614329774227970627076788377974442407597550809528073282017690946147718532202493090313728730817651645968076638711681001229117182603211152126995486016598249329779944029325782762021888225438186242724531060830535821199699715921671928176256244282059402423230360355397560318849541344033122517268571692876814572110274359581899170766582132501956758181794793387360857338833977605956472940588145747467984003226431892672916432131111911310414157465620316844360338904957647927032516090955968656446870453552348067560805974770001721505166210616849002030672523685551454747013344949240043445608954346431808159029478781621521898238754921591997228437535244269679966847713605155822946807499718883803306516863900550642574795835310568465970692609211086732530466977384302264797845122999066993938801768519451941728848311911664044500182921941811318855295145405151250619681408960443883395392100603365249920661347391737008994757212171344195029019762966513565713877140900656713540209355056106206590898523107914441521527808970230471391331714421100613351538886102504363480961667202063779827500068820932287721561102081745139879594444597786387199232502647526544666610558771196819109468397553685879474880664505953033116132383582882430889467361376718968266232674866903512111066475641965317860415216875475396254792677429549147341594703790093188802549634848169252942622885423838134683523263138639057381148236200427566436575258223797412859324728637848536529294356941449029584572469253760458398915500934466483640758311776053297161706295149831558925538765341343741312500189647204426845774085700976795514742413968160365168303812466271748297959271749741111051478959004819848313816924600756079504781990770506848875684638412515520624824242148829801808938146863073803376321219517738624504354494845053013146272969019319304987172932457682296731331682412233856137595906542184808476286229516967980613399236827523107194197367757908947283924791872915449110686106725842781528774355258637444995366115375886849410231351116444892628245129247044925535585834847665113624657869138222483428447833199191437530010563922482449167740368437199135850188728871377189487488683470297436664894656805062157634151421834450430652874768862168539140383057652114721259846042643758848671510116926299379465556275138589536104959842692482834711415230515343879282714856350742203276153478276)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [30505942512520507390133830403009046,231611788479851200372115216334167572590267636670763867589561391251473046612507,24990186706874328769009290004015678,3451241805188112453025934995122336234890002397068645237222154596788802,3090490886482430106997289271771923389243383087117665222834791925193052809570724452,37192905966481296632534,51428246148703092758561963418954713329300991995925194741820369,127328348633584936485983279323180443754853259510590858329937824904732830731946779328031700,4248712981639218249496684768214,206055327889384462457910144956625955800,3451292822056396949519761793624789436325552469655645871833216967420889,102809328925633356282842691164326577500046367250618755971459256975101633042583802463491863158792170465,28272963846573086944384771723320919206633149269665338192842425248468872163,23041411575373391781799358620019686,421294165672377008426017455459267450502966306318227831818204130279,3451248393433349276956623609456860387861917935794062166996031669971944,421294165672377008426017455459267450502966312516333840584613473257,3451241805188112464999287694238980029913427820530280178119015245196266,3451241810209916458938212282923658591557033170709534021457208899709931,3451241805188112453025935262796615490162262130072774271943711866661868,3451241811214865812642486231667469188086984260696759209753950261521389,421294165672377008426017455459268911054350942076915988391934209006,231611788479892338588699055934632828105754134089364611609005211455586472733679,1897368297558524705611244833869155849163804123088899276352475189332234024025762800,231608916935486825241313717080354637150450288654265651748269805789127113616369,3451241805188112453025935307398105887223508413144506091246403797822450,28272572868101017215188462038205283428134980920479793899544607296723004403,421294165672377008426017455459267450542590067688780120439282117620,3451248393433349276956623609456860387861917935787125975042738671758325,421299790715664671130570718837553926302983095879870749626961144822,276499870010681457507296885347427068920,463020173544231396954928342638686640746751128543143609191859948266941176137037624893039886085308097055740963445681151]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1634417578556447312185574873558000519282765209698968612224090166004639116010413141212194056515530399114849151640777814806306976815670952648808388708906163399916274727525923404238720758299063785543997691335795580492655480133362377105616428488701964779751228712451157342636804749665577209647864559013365294929882455321777473636312978513008294270832104156361312623483468141927430076782654883051493468813305675268073184801624298230147305210934353463934066643737819800403980864564993624989248589260407412623465564372605725765693151968627123743510547577859695402217910388171962029158909315977537318847256374710925597361220014423967184722245151887088440533503689071925402255683194109953591557713086493529965449637429842588446717549549297872604171092653290323226724844129611249722038200873880533181642425116107103976499735371184797288044790280806192963356211916283678409706611369388220102375630713768857164817174256562987229639189600257766153063458696624823465565982438431554091390235601216407327470163742227649231307671644494064872709750658137363549715756101385932877456388905521499054360741954780152701140480459926268449140060876547455370123212476676120086848976948788513297777304357188456114570869029161943134603315321952581871281936828279200589703167682771822072275063224651756529236972377198477178881109909315937471830234551669986301789320893303058840150168512242540414380001193622124645925569152825157726625903587321286378586180781563006725229178280143985914471670885068253216581332730277288350151336441973165815169647822173892023286256424419240177159888748590701357315009252073905444031795670700390851146265946888692789057597025706023842960215912521980420148652622056668281152510814986723219781394596520912966587922641933719764215054974735761670683825963147699364840189973510593921607087463874578247289003796138410051491505349061819599640622444447868214138056957337090896700150700720751969515324365323944196244902841634335488680424625814967127494651981596192429257685105327914196168670502786984427122704758809219413265546948378867313360933488684754750691597742716587681523121898538512132884090707890429050635690741194730866996072616061137494045988066221648122167364058691266929275317078327346934154006546992928303976176588598317562297853175319928235146218523237022127959422748853696319579581157634263699677716260518475640633162567055530369543938084124586622475725515533721516730705616715744837399500317184111011103704713482514792235431847345392921305460552385731892842851864415037580593224931488275806368177649144679776288536664521178127410852056540182662427591211104763483962064600683636398610465648680185589076548663315270707595919765626453746060107772630445163963485017925585185409804873216098801770689012396478183670301369375746550655400490388630219171417977505308009716163464325287356260316052642368117524249996262669858040555659964453041819514174934865406665474031980385704878496211035364768360085736987718705648025292373543446926388831160452560150068516730415607613160257811698135690738406874874729877511100)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6277772272711649662643931142378858484371994527733887446508]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 493 s14 11264 (Replay.Compact.unpack 493 11264 473263304360921612484356061075530505934385691114472644430110243917957209292927401194513501921364216338775381949158312609505890551645322506386567822290639607834857882288448340986623471448684999484412184118347255359796747139322362612674985215452020832255971907284147466975520382477280264055912197417699127222104542866722977623566417670703230789039925553194641986267075781205739560720448805674300698898136189630508361474452385389563360651216472235461505786718142551853843028999498457428064859356849287126263637947115125559891677414836205359359193705105925550743615938127246571680251057580894592804947327037091533445636596222444491021761601388911073629132697358301566271605006390524412039544376171228158558427617853015418214088782222765114094701103773899124607194662850054910488046553222361350278058327450131062166631695495434087047747073423393360272186700326478308966328765462083019116467043204593940960801263097934667528987021352661957977356584135740816545066114360660129545027573609842139671214294024727848842790545463977847742206962005720414455444918364975737886428824054053718534784160484814362781942898767943419371609733377033079005147621014059881346437388355330448812699937331725736536306133816325544454057000537181403898860510103417191627221790013349245270475894312788081956610882649922061099760869053258171547202749290430029433671480963348427976622187271735440013866366263361627947788523278659863590646216648531551873020818629074345037044922168145908913421689044006625074335379092919803833327607928367052725061591323723643044633584603769522533643586413964361002388937141157103533187390443193816332151604942271011070549332152912280513768516533525901516160767253636505627728790845017729152667071541622150156346532971957605556732110877380869866283942278359047833806662673366353124212629442158653216916601521105182585593513876967399092622757326746975714985743825702586600173530786492141803686265364344268109137984927984745163310664908832515364468165983083970929392395269707966691912693614035946111799795603212779607506610925838892694591868850509002985083740262708764712195697236563922382985916678608552194492521370310427289897414853659786188437569007266327062513724129242768387643470474760937437364278209813059622849714558449669311889145683077887902925041527808195032302710544866115815246396605460070936692747488940465618598020377108253876477524215253821843057329904841068916033891212830242666003557299271110854057743183849247989609383746006758727895820427168781739150632314533036063474645924651121944140822636148072810024645300124069093825566699909910412407345889395758309681140343135590358150747395192377432069049909055154732723978945339663413811896535102500441991173432369312993000896909876450550780899880471638086221148922975664029707674671865693383985926379492246614969462286552108936952458893628971361135869776276435227796252249412223012460957069826348088386197224602316661383245058796057852137536794464)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142103675809984530044469124790684625840985807496345851931918336 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11756
  rw [show get s15 11756 = 115792089264276142103675809984530044469124790684625840985807496345851931918336 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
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
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792089264276142103675809984530044469124790684625840985807496345851931918336 : Nat).testBit i → i=29 ∨ i=41 ∨ i=53 ∨ i=113 ∨ i=121 ∨ i=126 ∨ i=156 ∨ i=168 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142103675809984530044469124790684625840985807496345851931918336 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142103675809984530044469124790684625840985807496345851931918336 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142103675809984530044469124790684625840985807496345851931918336 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=53 ∨ i.val=113 ∨ i.val=121 ∨ i.val=126 ∨ i.val=156 ∨ i.val=168 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
