import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 37934023614467)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541129293829))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (.fork (leaf 41234571812867) (leaf 111609893707907)))))) (.fork (.fork (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 44531361882121))))) (.fork (.fork (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)) (.fork (leaf 114908697043081) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008611373187)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 29139004465157))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117110136283283)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 1237015) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782210711) (leaf 1253401)) (.fork (leaf 84122774184073) (.fork (leaf 119307280507017) (leaf 88520954912905)))))) (.fork (.fork (.fork (.fork (leaf 101715631349909) (leaf 119309428007061)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (.fork (leaf 50031738724379) (leaf 32437673615379)))) (.fork (.fork (leaf 50031738740763) (leaf 120407194820755)) (.fork (leaf 6862900449933387776138) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 18143888187405)) (.fork (leaf 51129505521677) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 105014166282395) (leaf 122606218076303)) (.fork (leaf 122606218043535) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))))) (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470673) (.fork (leaf 35736342749213) (leaf 53328528793629))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732817) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265006124671624773776) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 23642117529603))) (.fork (.fork (leaf 28040432476163) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 98417767637123))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528357404707))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (.fork (leaf 99517413499043) (leaf 125905692565667))))) (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005338427555) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)) (.fork (leaf 92919941079177) (.fork (leaf 97318121824393) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 97318121808009) (leaf 128105521160357)) (.fork (leaf 128104447385737) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (.fork (leaf 129204361732267) (leaf 8633913991695816810634))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 59926672416811))) (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 33538393350181) (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390292645) (leaf 130303739125925)) (.fork (leaf 97318390243469) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))) (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (leaf 26941189349391) (leaf 61026184060971)) (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416622121))) (.fork (.fork (leaf 26941189333009) (leaf 35737416622097)) (.fork (leaf 62126769446959) (.fork (leaf 35737416605737) (leaf 26941055115281)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497287824) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015777091735) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 101717107875993)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 33539064422427)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 35738222026805) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064504365) (leaf 68723570860085))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570810925) (leaf 68723570810909))) (.fork (.fork (leaf 68723570745373) (leaf 105015642808479)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 9371810785588751483038) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (.fork (leaf 55531042054213) (leaf 55531042086981)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 6912925767) (.fork (leaf 5839052807) (leaf 6912794631)))))) (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103))))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 48933703852103)))) (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 114912455614661)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291)))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59928551710733))))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 8707854109071898083468) (leaf 1695823)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 123709085556937))) (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8265082710607389065360))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 117112149942421) (leaf 9003002018649834406084)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 52232775721031)) (.fork (leaf 52232641372183) (.fork (leaf 119311441748167) (leaf 122610110881991))))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 66526426865737) (leaf 66526963769417))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 51132995575837)))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 52232909938719) (.fork (leaf 69825364451359) (leaf 69825364418591)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 122610245099679) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800609)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212113))) (.fork (.fork (leaf 123710025212065) (leaf 123710025113761)) (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63229100073059))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 8634112179769926238370)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430971973)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 130307497681093)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 65427989127239)) (.fork (leaf 61029808136231) (.fork (leaf 128108608643271) (leaf 131407277777095)))))) (.fork (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904))))) (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 61030211084363) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 131407411962059) (leaf 9224444023324234498218)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))) (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 8855513644349823500462)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202545)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 132507192107217) (leaf 132507192074449)) (.fork (leaf 132507057856721) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))))) (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))))) (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 70927023726687))))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 140204578824383) (.fork (leaf 140204310388927) (leaf 9445881521099734106334)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345))))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178765))) (.fork (.fork (leaf 3211535) (leaf 3326223)) (.fork (leaf 3457297) (.fork (leaf 3211543) (leaf 3277079))))) (.fork (.fork (.fork (leaf 3326231) (leaf 3391773)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3522847) (.fork (leaf 3178789) (leaf 3195173)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211559) (leaf 3326247)) (.fork (leaf 3375401) (leaf 3408169))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3375405))))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3359023))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (.fork (leaf 3391797) (leaf 3424565)))))) (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3359031) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3522875) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (.fork (leaf 3162439) (leaf 3211591)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3293515))))) (.fork (.fork (.fork (leaf 3342667) (leaf 3375445)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3211609)) (.fork (leaf 3359067) (.fork (leaf 3490139) (leaf 3539291)))))) (.fork (.fork (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3178857))) (.fork (.fork (leaf 3309929) (leaf 3457387)) (.fork (leaf 3539307) (.fork (leaf 3178861) (leaf 3309933)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3342703))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3473791) (leaf 3539327)))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (.fork (leaf 1138695) (leaf 1138823)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 11677319175))))) (.fork (.fork (.fork (leaf 11678048302) (leaf 647175)) (.fork (leaf 1695751) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))) (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 647179) (leaf 1695755))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))))) (.fork (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (leaf 92369580261406)) (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 10603847710)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))))) (.fork (.fork (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 14227767375) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [20, 24, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 6] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 28 0 [29, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 42, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.upC 62 0 [63, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 30] (by decide)),⟨(m.upC 62 1 [58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 17 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 0 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 43 1 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 44 4 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),⟨(m.bitC 53 0 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,81366276542476,46182978195469,151736094461966,81369497767951,151742536912912,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,340888606314524,464034445496350,464035519238175,94567933251616,94568470122529,112161729908770,367281180872739,376077273894948,376077810765861,393671070552102,499224186818599,19596021800,27651706921,23354118186,27649085483,55572729901,57720213550,62015180847,53959954480,57720410161,62015377458,62015639603,57718050868,62013018165,195732667797559,195734815412280,230919187501113,230921334984762,195732665831483,230917037920316,459649822396477,477242008440894,442056560644160,477244156055617,459649820430402,512430675628099,512426378563652,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,58794152011,63089119308,63089512525,63086891086,34536232497912903700560,178141555494993,204530908565586,239718501879891,204529832726612,239714204815445,459650896138326,521224621297751,459650894303320,486039175204953,521223547293786,521227842523227,486039173369948,21745864798,25503961184,29798928482,21206896740,56109797478,59867893864,64162861162,55570829420,32174977212080062009453,208931102888046,208930563919983,477245766996080,490440443531377,543217001664626,477245765030003,490439906529396,472846644777077,490439904563318,208932176760951,204533591281784,208931637792889,490441517404282,552014168559739,486042931925116,490440980271229,552014705430654,490440978436223,481642737930368,34536448719079703908481,244119770468482,261711956512899,244119231500420,512434434576517,525629111111814,543221297156231,512434432610440,525628574109833,508035312357514,543222907768971,525628572143756,244120844341389,239722258862222,244120305373327,525630184984720,525629647851665,31947657362,33021399187,31410196628,31409672341,31408623766,33021464727,31947067544,31946543257,31945494682,33020809371,33020285084,33019236509,26576785566,22281818271,66311590048,67385331873,65774129314,65773605027,65772556452,67385397413,66311000230,66310475943,66309427368,67384742057,67384217770,67383169195,60941766828,60940718253,56645750958,302267762492004626020765871,274910391472304,266113224183985,266113223659698,266113222611123,274909317206196,274909316681909,274909315633334,257312835670199,257308539654328,556418657849529,556418657325242,556418656276667,538822176313532,538822175264957,538817880297662,279308438048959,266113761120448,266113760596161,279307900653762,279307900129475,560817241297092,560817240772805,560817239724230,543220758712519,543216463745224,279309511921865,274910928015562,274910927491275,274910926442700,279308974526669,279308974002382,279308972953807,270508584964304,270504289997009,560818852565202,556420268658899,556420268134612,560818315170005,560818314645718,4107749085576597720,30507002302834934255472677865918681,379611858025047785011482843,25962752060549764298613802255945949,25962752060549764190503218990452959,3723878398533908715133967536353,33649887875507965694179,35421856273850892062950,33946116849130403926249,35421892403824187412716,295012731564574974149791982,25962752021863695295038104890937589,218841106616742743149580536,394127675786517427570020603,295005647204103767823323390,30506011840789485172599468301488388,311907879299243541086212358,23909610725211147211015,2416152841,4026765579,6174249228,10469216525,36780085519,38390698257,40538181907,44833149205,3490025751,4026896665,7248122139,11543089437,37853958431,38390829345,41612054819,45907022117,129756600832294,116561923903783,116561923379496,129756063437097,129756062912810,402469848453419,398071264547116,398071264022829,402469311058222,402469310533935,391706724319651455163306288,31289353326164871090481,33650536567599693697330,394124871286943072905269555,33945864629959086248244,191337842970933,200133935993142,472847183614263,481643276636472,468448598135097,481643813507386,472846644646203,481642737668412,235322603573565,508035851194686,516831944216895,503637265715520,508035312226625,25962752060549764298607203038761282,25962752060549764298616001279267139,110874169670,86178107719,37635807919851809476939,379619974628471217820340557,257527913381994995692802383,2079954478262363281442927645008,3842715805273699079909148070225,276870726549865660946780499,3179184782133857213496648733014,111947714903,111947911513,110876397915,114094936415,461828554846805744978694497,473913975381508598435877218,2476177510334555939557612818787,494455678061052546466845029,2535607095586705494856107430246,115708039527,2297839181240535331792960917864,23041778044314926414897535674814826,2060145022143449308805405741426,117296390357397353511685126152612004619517305622899,2476152119350389026202514690420,2139382855178826834701491671413,113021456758,116241895799,3050424500902124420003460845946,116243075454,5709682305685905030576451060872606052309700993,291385511383846930658562435,461828554846805749273661829,295010370147117758516138375,85080409585223917500413821525277938056,278084965896596592349352330,19797493857452180194914308276294028,19797493857452180284986300823703951,2228553225847193157073919119761,33650536567599694778770,3268312835528038054057002471828,291386101679666085457367446,102823137688,30830500685095895032031022117589403,2416750342639168027681126224284,102286266781,113023685022,102284235167,110874038688,297423793991242605182685602,28042366043830084112804,229723062631056051436032421,30550979072081988686250,102284431787,3773395991840173693419877044652,696981374102783336584288512231770890441133,110337495470,3119763651097492908273139454383,696979375635865440794415236090395668844976,66464969889521584183671066191439466932,478750269027835068952154549,484784271504135513069195703,3819501137640591801,696981373615926277934134157719443315626427,37783490022612003590590,295004909280271238586569153,308304126367774272855937474,2525627403204806843238224007619,113022505412,27747218134252147839430,2535609513438380717716632736199,3783299521305122794240196153800,2198802769024149202000746844619,470287788290532664729211341,1812554594516146522516192956880,105505984977,470277161668759962972721618,67797605706495997883648211980384342486,309522645683378482124132823,2436534410725430145571917435352,1881890119114936044387171766745,24015571433298488652639064568369626,27009186215327559356891,105505788380,3723877189608053071708579172830,461828407236833154376339937,3763492480381354750471275680228,10304702164991478401066422056653285,111948763622,309522645611327497235796457,10304702166201142054406405964435949,309522645683343295872209390,25475914766627096899847914416869871,3050424501049752422387882791408,37783526058004213338610,102286004724,3773395998924588214412358717941,111950074358,3793203041324257920268678074872,102284038649,696981374102783336583550588416830081208827,309522645737421677652578812,2139382855178826834700954407421,3525797111177821447951515521534,114095002111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 10815576675069495128339404676347431895660159475563269368128697986870787306013157085965713991561544660084473626277252166464007615726047770990400302777910311470343855669235859106835402049221897105068240618209342218012367148912225713106589622882141878831587990215351832206024667420063961208087326621414465550733541550112226632260461421618023134571064456030194729132065646362696181791090654947918879358153852243269362615815733508287134754948651530136089272909269592062940942602743943795768876110102650011896217045031785277297113861856650000455125497074664958061524130925880291273944511085952043436909374773370606350635968626334710966943592005603338367275357439939201227142056474251197432269055284187770098964525484010032802532806234156060251197890380083723339081738273438508469692234317706653658455317218170850691922491550621370660019979094560892949272290308629242493320986956574420628726259532417314698220410641312870655134611725399916064136070478183737798394478506312329425361805833087627067678328602139285676962731226166731213777869113377360478546216215279471235740049687496705886630889989635332668582931593220526908975515973656463574298214954571572805074069559544259367834608264086418304105311210340745372490357054475740297919407727419685162040240300959623048604486556637844590624021357742852906993132974514147864909597642446503638912005885949975041973449287431209384946845206807251554812163753522284038591414944074633286483002363897341823056450306965665264974067359382643596833811304517604361438955666471477953858796307907967214912204117144780780066800006928210945582065197746757182589131240520537933539178962656379372260048076160593228664318172473433073070931027132826485680071831865061062205414137960228525581318274168456707979008034098805316646470516229405044636741531444537261354472058407784324673375421176233002451908118514802889456735551034740492180609984523552411264249717456489416060395479394646309853424652341101041173525468263983695571167894241356356301354258822991520093550576497916540496133694705175885121602198523610059950469288243023673109174283431510863127280783351803809422950362645073690487134207770595104934924126507590379135392675016033571555347424500838092180059306563494055877135120869397925373476788067682133043161457903970967618661098137650663064777855875071920698297616465007228501300129300426052351161739693125150054932920466338108209570444296397780871425546157906565196070588426600773652302579113311668446079659393232411668197512964379647160997289154830373634087512147252571287840889556214355794535520728099208891441332487982009927069533571964244444171566841051506552893772424642625736712882042104391577947777523044359800461357558170352022968929899427950066558447066695944866709011944984463860724316960568655084035553811421403414185873243239582928246250772718507841338936281973773165301454224083078634190533753613800787090817405677734840670903539246053683952812326758093652001672684003346340169983722323486070313115000870163369957703240710915786317831559949941491366359306796681024437244707922790811862654534607175253175187805258865332813125861887292183604093699277739191275757269573140944710011266735697285691821546722807241990849402099596994143304903257100333823782196551745766243292745225295352694788153840494714181532239429953904771805552213539273798101533916580856627983910588427056771642927102939965439224327747098734392200730402605778270661020879595049756264659427724237714616127305313021103409318611615492263387161275928414967457588958936749919953078106305067366367352400641930498083377281132565538401197630597774026159935327003567315737842209401652811328746611903113762599590679939978589638467602482768426585509389586825868328605950309175593571666521036875340921369913943988032047313025569668361947487591783982924301964781771946566685346634516135323117945286375012107201984497348008488168223445776569120909286882202334515810481679303862336633920570287171255912493059446033671461590099249762669128325230332725164566936830531736121040838717431356273705386518896370895766165836124605546991616351305068102051280829360355066179607956499615236521265095684767252214334828358856545400404652865297537603764223808014434387690029764074000598305409089091049610185718099251884066681742882923633935941474592262020890637682017602550442785246663534284796901841165404532306328940221653507653257648469442562)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [102820712961,2228539926482603772240298643970,3723878399419406515654096589315,308303240906033340366393861,10385831768338971542009828030419463,2357267556681259363553881133576,1881880445346907620353327534601,101211345419,46773449806549502104435078530350984275945695023632,2515715415833966857332485722643,2218609807291405805607284118037,2218609806404935159401411449366,2079960525695456527984223687191,34536232493505190302235,297430878405763610013012508,3050428136091370625695795515933,2535592586705838537843216519710,2535592586705838537842948084256,2357267557714277038278685790755,25962752021863695295038104622502436,2436495720376259463441191572005,308303240906033336071000614,308303093296051949375623719,37634654943360616010280,114094805545,2535609513438380711117683921451,309522645683349892941976108,295011697718145550341771821,696981374102783336584288512231770889916975,2495908376091331048757339099697,3763492480381408740881655829042,302266581756288516842918451,309522645611314291016176180,37193104116044647141945,25962752060549764298607202233389627,36602664210315653419581,23204007592449161808782309384983103,25475914766626949163754738743677505,23041728504950476403144989771960899,30830530399284500837764638853993029,3109780340941191454815375233606,3773395991840173693417729036874,696981374102783336584288512231768742433355,70456386216624323759461067773664432719,111946928721,86177124946,372358007887384040822149716,115170382426,2436495720376259463445487063646,461828554846790351815905888,3367340786149004507199608328801,37783526090985535410786,24177890131257704209623073411109476,37635916008439206875752,30992789678531565930422283925426793,3783298311641415349487571767914,30992789678531565930457468298039916,30830520495764186554687255288386158,479948568225676996370371192,4288379048182891887777912722041,297423793991242607867564676,101210690181,696982703249649478249851455884525466817159,479958604479581744309408393,400169500385016218778800778,70457359891139638563532955323616924301,2050258427971106184604249133722,110873776795,86177714844,1709726168700643953528755985843582200517278,2535601046529722133127358354083,36602375922738318578341,3733781910583005487027845075623,696982703006230821012279327862065770959528,30506001937269170763452083643093673,25475914766627096899847914417197738,696982703574227489305465605738508566008491,30830530399284500837764636974944941,84567102127,73112570400034631188710815710216786609,30506011848043778176258150432543410,3783298311493697204734609822390,3733752895034952956850416652983,2416735828444972180940004954808,295005647204108173386584761,114097164986,115168154299,2047375332365407694500056957029573159162556,253228318989209752806616308309103350466,696981374102783355927101626065835537732291,2436488466673677722497690833650,696978715322273227601225813210044405650173,691534197451419366315262964140858274222847,6277844127075121088140489958265993460334942839828387730204,195868859424670205243167517,227305210955793596409877278,23203690661661232960485980597949215,276871759909884336914338593,3733781919733707576651456385826,1393964742372168101180394822171437873500965,3723878398533908723922275439399,116242879273,20771693316165072999090471209931563,30830530399284500837764638585557804,3763492480676610742045980365613,3773352469772257303688145933103,2436495720376259463445486867248,115169989425,23041728506161468258095874416710457,30506011840789780536692826153063226,85080734083956028483959120700346536764,116929364535008975707415477950439360918134113735491,9367738247823555503598480029703544266689314613725429207879,14273604068550348797564091523446837498591744840,2050241500943596243540333531981,2436488466673677724694029636430,102821303119,696982703330828645146361929322973008728915,696979375635865440794415236090395400508245,3783299521305122770042350048096,2080014525801965732134944946546010033034081,5709671416650001023973849292221371735811724130,30911659965154702896478035426972518,3763492480381408725488492254055,2337511298759113074572677256045,2416709232076940659095744844697,2069166696128345225447508863902661367043008,213351479155282403686396023352931914694,3109780340941191465814249509831,25962752021863695313034906650448840,3763492480381300654490599134153,3763492480381300654491941311434,30506011840789780536712618435154892,25962752021863695313032711385387981,111947453390,3179160593728676871368181158864,162184964378319173067663356096038966225,51428197180686628783943139530176936892913055365817544439927764,113021064149,86177518550,37193104078661251797976,3763492480381408776077034001378,45278907322836462327969678582071696190854450592079950929395657720741139447,374776154674522877107835897,9318339217357656312237179694032307913155411977249481462783]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 529526953406727183007385047265595523652135171523771832280199226931035298161397956680974438718642963077998249252306400773424213280953634680171342521383516876846438184281027556096138378050255742551639063756399052644085576006230743996959559921261178830312234941046921667085957306843016982874054076893189025514267560508975098502525622387486835907477692499506246064027178413736554797731528500330614893456210181799305045393154698360292780628370023155390886462555439315229383854274187034864700555561885924436009923545719611332609635192109789463262905231556660858481978232432665374275648430949276609729799989555897306508348742066418370194502613250553472920710542804985366286654849193764322685633829039225683132317598424246244572456284311083450052496765395473784522597925060635159638860600971194102527182780939951852999160241366288490226902524819213616984275780112340591687232512328255518161852784176705180774050571206053491813490515593243771789647212078177380142099920920490608161389329310465629581842167460842351698501050901510966881331847828485132422995457903986381587300416710694288373995868606136015737718109031999346309843111506745823352870316111720224193190563791249479900547170227319826564222496553001930250455231128398809224560941017046898042286086683035875944773250662063890581323886500917470030106967987783605779308775132254451764153322650106019774506057718537488230161611833605328750687649857350958797648581936681272402473262654598405217963142752211402827761059503312187436828264101547117322053973792951948395650653521897659971705140581668215206325933764242491854403598949305421933425821818535287928366167993988208050547139794730946737423765189169469033219864871627966715465215389395950125156251170698768400493522562055442239528465240696150408807889717596069694543249668649850646969272049832526859702851217339622933997581258259637781996745791388185322080469151865200962394697958363350347162389499414645626851469788426145506078461482594893634263462488632594101715849985874544904826349523471764015381295333975754008728914689744697191419666411861414832428441317523219211435858274268646269540322359836575373955094609751828803954157133572045932442229759443223917577465928564034712040719400183996607463035812063593118507977377078381638967043376263030286774201915444570096014097136480154494549981518317011201355661450734477879412783776477277599916684756427261509871544972728780266443466906810875838913140932601716392130326784882951375700988506940803558513394997438853986625806434856011210003316428090492263514225266205400793833184028551509063759332590700021283321679203096410447886808081336121207934231417256269863772615201062311988280762389669184703694680292385682670784801787605443575618781327133605326834378981239461714306135876836079304042180213540025630932397585550192860324537485667968162409718439158533245603997784582979403378611965026740470504692769470907973768061766283085783998345623599227863546039790966205677245036410671953302710359699354022867074162884124445512677946181576612243279838156304507219905604661112456735717987867392893246905295714029706849320657385550686346757670917132453256320378244341735610065452220808425848262055560280388746492418026296443030145291357339185579522328555262988744917429021103546101655957058366910119669892911679181151955412942495331407714436888064445220700950052306719861640899658928262352366)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3109852885197285618142229107731,67798417171261757632956485501488141335,257527470516024240295744607,6277856101158035740227434024551052462960975433673187693665,3050424501787622185336264856674,36602069506435548484748,305885979580639835958940813,305885979562621034839184526,41524357303592141374949908967348595060851492593269911592870792269495440531,114094019736,340167535031082778940755340069540972086091253329671495851489032348014562153628,110873253029,86177191078,295005647186089369313842370,3793203032468739777818263033063,421298986829800761364602531632100021273103202884126214955727754512,253900692985116129179112722,109799773461,2080014525801965717620751525415156205393175,251480184924657298249782552,461828554846790343225611545,6277844113555383487287508414756115653566550905205518406941,2416716485041508486718147040542,249922448552422044946299815446302037282,1822468994867658184605565195555,4169663750920776907672069608742,696967412583903376551116235834102146798893,3723878399419406482655862363445,3109852876785534289526578058620,421298987663523234387669531593928899129203127205696297000024053178,3451281300109727837099189403786033037979640888208657313792160944788939,41524357303592141374949908967348595056198788930072923511708983912442009037,1897361960098366057160125052529588392728717695061819636302773074125015817577731583]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16794261152210859931529817869293645867536911552049044758150662209990877169500054378749252971460816163337628477017692533206561340485402956018284229161158920600011688560870593902829833293160703519793747862020538591060455676794207303986412140793570947046942592246208290012435307751707479210641527016755146558627909127124886812668735328305655693554152553928727064136652445406053936816129531626263281496816631934516479431904144035605636176758315352723924139147475019895206546056948355780998854570309523686241725087236549562707884384487680015712371384438457973135547334745089481174395215299581633152178947110379305137660080629927790390968209457539083270255906579420857056829177263793246323094129000240917722433901841220659963065455634466575350553915622593492755444439359148110407423538753505316008786261289930474744711686295741854148359388193229898683662458302931020008167335912458913578757139245208849402028433251299886385001994609291358664384693315481108265944278499455305737909256344122557048187115262215125359213318665295586307489150586478293358452788596883343482914402380665611363969350945500953072009004993509880549274704219446901141622348202209222539184222993643002062614919520820290929506682585933626939383885749835104412076273572210556444638898440372395725112517794181123566838626231297667794236025053701030176893497798596151771616125666326268724377805780113491512347513170211731525378911755110123437718080168754384886792326650678262152333301116084372139382838790729682922257236102857844587467565184331038770296460039176248069530926550646830771238765696013068867819388829592600669834337910720181739772284002310185956862776784639324587525126137540055699329007793584503964451952214919994948039373446225322894547121178169684089493252134288019420886545598560671461186227483056530536097798166015512021519255099889201059352620595019708164762024308954414701502848465010333560566915458496353956881558253185797838480302287166337077682542453009770173336510534297799522751681259728968184486369796683341631082913944447694928091942921084585326941026075273534143444138076344360488627561229398693436058725709257433651713391615152467589105347829601421658926358951039703582534554920463603847138096612546309374964110600096721997908472859370308219883520286095656289506396818677368439840536963937722833307238266643051066005535429133370395186502998174898465814759335313120385093266666244739812864134077109625912080440081309053655206330262479853624702874461855008067378249916596149769100263826775247982467419086877654126270854170811487454522005166883139026231742053018223262166305703072877725363825897390193007944204036098156565970642673197481830296638855350196791862405727615703280222268105805242130600420552476698875235373887274633105212291970187967360156681760212446413258570985610782325408705917418129488347711159614646237419796680731034124394471626072545280282425315708622305606479056184739789993308433001649014653)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3179184781248341435964895008318,372366714822651027402135103,3733781910583041515824864040593,305885979562621037255628471,4080328958813554384592564131522,2416686261748444168401519417039,388074338762350189234427600,30506011840787714231125196656088811,295005647150034184015812347,5397335743342004957008384139956039195459458812,3723985992931854458917058516743,51428098978247163252531292358110683913619160176033924389967642,23041728506159402222755220095014683,105504741148,67797605706496000835523644320311875360,15543189212410745095503556614418734940950447542007557963443422349680971127774260401955,305893801864919384413312805,34831632655246777521959,127329806013246531884732919408824605979878709910213536980177120427959040699018425041590059,25475944477188039748974511996180268,3050424501049698372594478257966,111949289263,3733767407458171298338078070576,18824344290380910050531342291867443,3773395991840173693419876521780,696981374102783355927101626065837685217077,83086648750900355681845256572353124151,287123632921345234632269049637967238970,2436545287220325404174139561787,489630011036498777707059009,84415795448678549124518348053125011266,3723878399124258614864468776773,70456386216624325530816945786311743305,32470161148251430590283,2228553225847625515833628432205,99063207758,2047375332365407684828060050160025454384976,84415795448678549124518348053125011281,454574999821002989960435539,379620269776376397172643669,1747775316915505365225059051482657567086428,36602447773617727248222,37192743583977506772832,37192743713720954689379,3783299521304906568672933287780,26043881735241000870702729293338475,84415795418924466409387185041652881260,3783299521305122794244491122541,84415795418924466409405199440967669614,304674690433802035743037295,696981374102783361978372380764608531011441,116241962866,696978714916565614411619260651752140183420,2456363213788789816722162227070,2436495720376259463439580764042,23909826915584906827660,302267467254038449236809614,295011108088938300936132495,33649779844097590302609,35420667275173707650963,36601258895891119216533,20284846164662158320711406885869464,696981373615926245292694270235690526578585,383168100815253521239532163320635263188547134939371418,34684040540910610683804,33059484033738884519838,4540129834176255909,23909772878986988361638,32321614270791040505768,3783299521305050712448312383401,25962752021863695295038104890939306,696981373615698460698393135481845781010348,3763492480381300700669818607533,696970071039894946381681397786508253992878,25962752079892577412450068075026351,2436488466673677744489534003120,37191554706249824999346,34240472037204135483316,3793203037191682791817545258935,3763492480676610709047746140088,37486702611429177890746,470287197922664710911760316,459410703171527897864083390,3723878398533872701722326570945,25962752021863695313052498836494274,25962752021863695295038104085501891,680637185043761743939122031412482794526660,30506011840789780536690616122513352,1125473186451626877995780006771354576774523099680020435,24015412928616427339378711030011860,3773396000105323967916474636245,2416724952245188739340851320791,10385831803405642649062245852813277,696981374021653709050014098948264025003998,25962752094399687247816819125557216,28272896454932736430175769983988564109777348203780222431746119837934327777,231612230515186125735645613895247048962164473075076043747877684553554783541218,231612230515212457022831160568363747100749313502505666350847113744857116350435,231611567839723378460105007653132908158227355501495760303575528218117190621156,28272990837788960312242660133042889911938139980353522973594622075029329893,28272896448349914633789101704814029463567565864923394412837146651672877030,231611567624017473835714342622680089323485469684968982320281519177985975818215,231611567853193477761607803793882896125175780722744105378815052321210388879336,231612230515187772244637358328652905469816736680647861386377459749214290352105,231611567623994433959426989283702978452223735284494002076688223326804345001962,28272896448350517554314771326272240237888375448163650431657552613175367659,231611567853193474748059520404539038957064359752635735248526958105890535675886,3763492480381408751883483224048,32174472690159777060849,32174472690159508330482,30108185147923100735475,32174472685761461819380,27451601799733551110133,34535655966782998517750,33945143970446965807095,34535655962384952006648,29517817253581004347385,25385530408289024743418,30107896891158669957115,31436639013189729228796,360275537912893099765471229,442483380261475680100227070,336094070185619924984600575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 12346941585076550768259340958541163803971575674911973025191473552884919489298075004413621319774292649994339626706377236777041162450580530242768405510973646246215417076270203093155370952143130048007173919157464317020620111296232716472855813965310485523265950878977333311343925140049833656287042585507838966674315667987137760787038181086399636581551971641294126215960177585148171760912765622246082838967766960992147766596375889046647548145223782736188790322803720921590921665232044291766077721505215804682287098317598103550321551705317534696213824450481940103579015157053447250410294701614240532908219426685669697006973262420118426145271267543937846178769642145398088325111711157232190095699773529843971191919111422091589946467047640674792811988529258308214414733642594664756036544412153371452269226841600748105662946008821346296320695084175829596679219492519452079064924996971069577667037266297935299150828537154491681943603242442674019088973395465809629642301618756928888971976714469964872345546649991155959510879341839439560052287837098550864427534460691230679105303902030905403176386243139454164876665909892935058413344665165922616603934611246895045173453725180727648670568320349853626316084729845216650243904511734080783388096590843823725874958002097843146054122059496589446469705365365816470502068989594339557021086370364097479937966819581311468748532615836040447767977056672414753864207456905317699559228550145031977487710420757435295595183979335494578124227319830744296776105301961247930086634385717283913577514528439096808255277073716314115422295929733223793059528532639076305566426288032881528115717023278979537892439987586194723215650420787847347884339877552904242001094532206866378478127775745477694527745872617600609410762157718245478682155092911739584247486767213733284621609675718603310029438558744176389096093970105403922233902157465113721780847558081838595777526875838739340882756727261093784067608528440077051913328315283417703702856581185575790271757394322252243933976536882052620288411260618633973670677570084221043608326360082334424003233401647397415727126176644966617374349387855835385507366979310707997533566414865152730172024930580090027332595269421776730698957088070592775680886970299397929404306491492549088681199166291929072886790389190606287780566783223128866626022397144943110880924727934568227050500887596488676657402796566154110161213995713263773925363030872477631080909041548744725608424654585765758639576890665237549215679851065909114662326207943582042700839835047342130801738272184373097610428623129406718518336248095747247996665907705422333114621306337302950536021959873018771175673080407480073014090971559521923408978633512915071845227096368475822630050854551025929980374627747733997884557817611417850256928566311138772660832583557884837723632559133598208878952646566919365712039518841308825590838054646678222759036812752257885443912878429996743163656168465101451469744759194664806103439881666339840489924494632972260382931711677592422401862895885061121007026243669312862375542691122024709361901636513560990147610252773738067270498820068832069200286329222247409093434490919735615852215683403770303577757850327747688167307491993863486972921389976962322560387783189739446328495258755855278636168343494990124389739885676970638991144286052774774716614258925256884)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [442485446314837330271344640,355439244482743809409619969,423142632912737698656753666,423138205676134613663029251,324003336069786156507731972,295005647186089374683273221,308303240906033340366493702,279289906697023172663089159,297423793973223807016081417,1257898213499540007081870235658,1257898213499503969488221247499,1267801729533547841065361479692,3763491271455481050856539723790,3783298311641415378067089463311,3109856503562975099229216086033,30911660032861337989466484223645714,35049271596843900279592537636476947,454574852247050402700892181,493256788495342665231177750,493257378863210619048630295,4278468278593876283036271450136,4278468280955347790035913349145,4090301392622498481251604568091,4209143638755366494641562392605,4248757717651027156438692468767,113023031328,116242487329,475112864947218479671547939,475123491568991181428037669,484794307758040261008234535,484794898125908214825687081,489630601404366731524511787,109799249964,109798987821,109799905326,28272896454932736430175769983988564109777348223605396947606423673940908079,28272896454932736430175769983988564109777348203791102764122651500506683440,28272896454932736430175769983988564109777348203774177802648046692060796977,28272896454932736430175769983988564109777916140977819508661336396169910322,28272896454932736430175769983988564109777348203691970404138344339304978483,28272896454932736430175769983988564109777348203783849209204963725458446388,28272896454932736430175769983988564109777348203786267060844192983807858741,28272896454932736430175769983988564109778565178085136362114902708211062838,28272896454932736430175769983988564109777348203691970404138344339304847415,28272896454932736430175769983988564109777348203776595654287275950410209336,28272896454932736430175769983988564109777348203708895808388856716626663481,231611567758808976835999907708834317187307999780867114452254638696259960870971,231611567758825434694008948339687397387159074119046517179708899129749545064508,231611567758808978443232203085023141038861931358124718586587204159954637199421,231612230515204226285530947875172211405835268243997784341867313559338935556158,231611567758808976835999907708834317187296036485427003282749911965553121564735,231611567839715147722804794959941372463313310242987861369634253427790563940416,28272896454932736430175769983988564109777348203758461766993056512789616705,231611567758808976835999907708834317187306670552871329536381734889199143655491,30255578934535570724932,34682797512225863112773,4863988760683452488,4863953572553267275,4863988756925356110,3451281297096620918412291049100107706460311263920817768485256820594769,3451281297096620918412291049012994091057077185431672372708504125741140,3451281297096620918412291049100106376988837432078296272211036787873879,309522645737428285192542297,36602663928806581246043,32470161148247404025949,1897363773877858748329616504234368544213248372872477301037522597739890888886098017,4169536812676645655879899420770,2416677798529620899475105159268,295012731564541987458783333,231611567704859462009161694320233745309955952678042165967142170015302824138855,295012731564574964215748714,231611567192600728073285535942476628864158538497167853411904010883792051804270,24795342688717003561076,305893801810869576514279541,28272896448349914633789101704814029463568458320679485619757604882627860601,2416750342639167902335458449531,231611567462206777164829295552892865534484231447302640285318810318460779665533,454590496815459948310567039,308303093296032159240263811,302264663006639271734515846,2060145022143449308805405612167,3819512132756707465,2416739461273719756116578146446,26043881732822558899625518589286544,3169321156518168458377012189329,3763492480381300689674971224210,127329805939107023057046115133154328323762429561238866530901785767892087226461462985185427,167502525477800362327216208234809530518,15543189201553138328971836234836559461920665574919972456843263595794255980117531465880,32174472685761461917850,279812878904908069674180437794372589726,2416739461273719753907621894305,27156778182317086840995,1881891329073773311748234582181,35569592490168375711911,231611567192600728073285535941745878045493087038066010995545869373963548661931,28272990842725674949541525248709127139805943878245624671649273704755402925,32764300128355721910447,26714110365535969745073,2436525944407211570107343935666,2416739461273719729718365952179,2238410805652363463629657446580,2416739461273467446775104444597,295012731564508993519982774,2436488466673677744489534298297,411048357058066173695498427,696981374102783355927101626065837685741756,218840368692951995351570625,2535592586705838537851002165442,3763492480676610673863373527235,28883300214535773545715035251448004,443691420259010822885677253,2387020430027524740010880538822,24339961177118137820708011818653896,2416730997464582686614689028297,304682365432396758633715914,307092543226093552830650574,3763492480381300674281539541201,279289906678997778231400659,299849025048558531348535509,37191933081186291554519,3921925832277013384419533461721,36306615475246240864475,28272896459872464395066693206526325055104473448642746894791770083597129949,37783490024808610928863,309522350535433726526888160,3109852882245806566348700850401,307100218566825491315857635,3109858921414632362678089488612,304674986644565520563869925,26043881727984345999176293940336875,19148892559436573398894741836929260,3050424501049698372588841572590,357857391305911442713319664,26043881727981984815934859117730049,1125473186273193690495435806302118689965776031868655878,960849642022646730094657479791373551436837452177938715,83086567542033778560863185592665512223,309522645611320897482627362,1897365583129253079746249789616419363567459792368615428480042401936933037896800548,4090308651047897095822404163877,2069121502376488532258625379062502541662504,231611567745347106061227676401702358732255607656067226614902133862022700243242,2436553755900015493231129434411,231611567704900604645070369885237700975891944967874376127481746798675363797292,1897361962638545753255027940593190688723685170445203175054072366149906858127563053,295011108088942715088804142,15543189207887285298883008102482686198409849078223930453649669937315456432065284577589,127330231016538105756610702218991651113323557511868519793963249274857267193973715013376313,2297837972314715717163786213690,85080896432399607344587011642351163708,231611567624017473835174892218942998796545660938274685073815215619137208228157,15543189207887285298858319106272605369794083520122352345506576525004982964830897871166,2535609509748491449034037270847,231611567853193470328881812990293442326033492657061044728821163985946098440512,309522645467177120492656962,309522645611320900167080259,27585275530803593029029814809532741,411066803874197477285042502,2297896001934901052658784934215,295012731672674566862412104,4169536812676645622885960161611,2228558065830944903022669633869,2535592584787124932802786138446,2416724951802412882353000192335,2337507670653596706381431478610,295010370201160965587343699,3793195785555478722275456653652,15543189210600278656779560357453224050863018147206725502333365533184872549161295059287,2297893588806168727225953851736,309522645467177110828194138,299849025210844260129282395,1350402617231220314772453588674158735268188,291377246143254120304482654,1897361964515969059030566800525503002762082952313158610385910078772381748692949371,15543189187077139120853800173268754843123292481534606443082456256158955707127842118012,24096770406033785638477357816879489,256315592694814884812986754,3451281308144614229797454663737168513734448915830913935163406152538500,34831632655242214119814,25962752021863695313052503131855241,2436495720228595419067758451082,15543189197933641338326131335438451214438645229986666420188612461813765848205980768651,230931840426270136929819026,28189921929233952086420,696982703574217583366856150860193460918677,2357267556533577324573147830698,5665069925588325581724286560884501049091496364,29518339723916216670637,2535592586705766480249178593716,170160494612241415298551199362852592055,1043087760396302249664154434990686857490726456437994502340177577313179814358069482372155218361,696979375635865440794415236090394057906619,23041728512206245164304390127393213,628608254103506612568437919512816461300472569293975172124856490434,309522645467170511610943939,25962752060549764262578405214034373,696981374102832883207163850541287111137736,696978715322273238481558189741706977778122,309522645683378491520424395,3109856503562993133419739552204,193451598171349688572156365,2228552017806835285577062619598,35568511494295473494479,27156489916752268073425,25962752021863400093072132722432466,35420775183421598570964,35420883505112438839768,290167581445112009000786393,290167582453918325531744730,25385314167316786223580,2535609509748473419229479868893,168822178809387606603971444087015479775,25962752079892577412441265270200801,2694010198065413158121932855778,15543189197934966473624715123685638687564380841170672732295125081829875107064292743653,259947093583189105867266535,2297859734160186512993977932264,276876482852898333780482537,309518217906306064357267947,461828554846816746537982445,290175255524937218701302254,1897368297337722732536463387917162086705788981588425392415828108186682315636644335,304684728399169200084916722,1611747450475625213286473300916752916552182,15543189199743003160600745537952346811294082339530781550194670649776570568830390016505,291386101481408735602809339,10142403264401336522611082166311420,35421784130496021436926,4209143638755366494642367699455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 773780100500856272338006585896513389228372815952094387452744912357186446344676025701845388883784271135123818681778957346920260545136808132770475403472816174623983679909817448367309302669430505700583521250091434824103462240849048381602334942856860220056804649682530810244148179123360124942039688311410638741437294702749752299538724769857426136235843139969423538265445041100927812814722334479230911272750373433887974017823914352814027456166930361329076017963968858671616037409932622689446965956779984045279389540302585837171604624074031178475772744512283927797364243367692568940690837323926995034043575261815307176512471720176592886527905648345574845473488260960594357470688940903031683820573352881135771467116669399371856366835260833396795428803414480683286986139268036094465649828052502584078888819772557641229797120027477097505731221094872031232451998325026549536571010167420802029361621204893151153900808181023950370331811319785502870742234170843019672919531086668276147799779449397268629226009625151388666420967579013516488058806899481541749351678336089916960610996420797242226519037124720408963134014375001458944167541924437050449167933561282689113243747372254371720477826755409387940255020474618731914107034559929207265751673367299307863400512712487731609542176487421276157539395566795406555554091782396324912957725813034595909858151756204303344349033783644859783169023221130950560285562844267193323548472844511199842658436381620639801455437025522326751562146915636776042002528178726580554796345975692470498327271052145000530907628983146289484663921433408788066699595841868899390236506801194786159378432432806896234056508465465692965906319713494945936630702509368432447252225017605068887766092591324257167327525462713748728733726257526399123208247842154200350650552864393375207396842331897276504063038387049542774178850075899765772026833485531080859583775140193266862264318321627957559947571743612871006590882521980606739300278872839163425221643093075556011272895177245866365732448064888824147890373911686963569393059272570523409083756566209534012594752337155345600444795144264367563180527110658582752530739341657989802257457153487227254643418683610657490882277824358232958466206795670059174187825742220806374200500400863636820254491858755424967457797867802826559249815866360644146714368411150870681270627058440763634695931154620785740593651833178395342788943461248138095164628514201737209285079479851849551541498636545694320610566720575648855115294465187065270050456590368374522982578946990291157021409374480296615058899047271948681033729211688492329748743982070477542451372820549175885796894259636646384476222391830132183961522213466760393223234012074145487437602448669353939289586072118134783410340130727982057365266403845932166422443913831289158780852828727057987123662064443257373623589158819150493792525780214873695374379565068354704571913291930043523341243406383284410620907339781832928417329641616781689335768323563266975209149157252090878304788672378593606762229845055924476057626036149841411498570117661051445662348893788703131413288530884431937803579839999140054305120811196669166166744669913546020305408608049927235854206007793714230405938114304440525989600063663181895253126213535571035026135530601334136261639896159258641269391814793301050996675156214615403295493049797077157187927211927709132064313604814033637543691685813614783062641996376525764896403501677633776638320381950882338278225573106947260004916388705647018819323893891287678184246008833249738052869807491610776050094579215671126772473403231888214954356047371815001169730548595538497657295698231582100087926478412307545630653628340894701033929655346844513237028566581072728679928498508909996812575743938804834821028017410588889929765283474545956414384121127073158391446818166508203403765817822125349037028759772110900574742239796010726)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535573241236033231802486790658,229723062631075845329590787,25385746407323602491909,2436487257009826217531498338823,3892234614885201898028365322761,4050661917871631396599383661068,388084079850297963568536077,3423140386208717327,304682366206947704148236817,598938176717083698697919002298097219836434,304682365954746121257392660,3763488853161210035830299433494,28272896448352124590438744931964669134914926348385960386250639225761208855,73112570400034631188710815706995169817,17525824341162468728607610947967516,222466703393909317098969630,304676020545159103629892128,696982703330798934589699265315005591984680,2535592586410672580881959852586,231612340983608729186644174837425169529291621722170927876129459927767634057771,67798741600669224645452894423341996589,3763492480381408725489834433071,3723877189608053051911195859505,24339485792427016597706669793253939,36602664199304428952118,696982698705854903084097495608044758768183,4467867732049304123,3109856504005751019983640271423,696981374102783336583550101968689448753729,305893801954896804196719171,32617194543530491058756,231612230515187772244539212763158126145073337976538472710592542813886450932293,231611567192600728073285535938091856337778929504363973108823152497695294134855,3763492480381156539303864474184,2387032521352044518912463149642,308303093242002159461767761,3050387024349290319090063153748,270830670784978366701148757,15543233682906165141128960064332585998029539543347623188743972694184994805032491588182,36306507388855183972952,25962128096456822802569696576969305,19554233678300153756698561294375514,25962742157029450015565003040397915,2436557382677474330519436204636,3819512132757789277,28558890586300848794977315641629278,2535592584787124941598610725472,15543189201552696482405908302951918819495774001145481242282395557931092426712163457635,25962742176372263129407868882033257,37487819466748268157548,35049241881443712377145271124761198,26714002272539253152368,2228552016921805903403476589170,85080490189924980418096507144166087283,28272896436826963432227615949485860399273595341134386345022099072110991988,295005647204103770776640119,3486308759976618446887509301882,270826097397764715659139708,74445774203715786664649797383481399934,7871280268180495839052870839794097054446156415294616312474,257528356446190115056556699,33797732162838648167072,357850307612056555664677542,272040779520321841877621417,37783490022612004641452,3367337155682124784364033809070,1897367392380647412811803282913060124316019999712125829116273370100912419888863920,459410703171492704633395890,231612120087274199985232731477629363274138169524131984401546785722709574589108,25962752021863695313052503131855541,3138925056326713173724117194342612265798562028425484376761,3179184781248305345582339824316,162184964348604985494857252019271506621,3723878398533602450560311925438,281709381649664939238496960,3169263123504034417097611057859,33060384707474399075016,3644650234838800546445638769354,3763492480380742148762907876043,243021246520722781740604109,4090301392622498481252409875150,28189921856644709292751,1822468997523502718130885728978,37192869922289237236439,33797822254624552360665,276871759909884328860097242,10142403264407387631154403240319710,2931567749578026543114636860128,299847400960540079474612962,37634654943364911504099,36602663981589582617317,3882326258719940343936451812071,227305210955813386277001960,37192960029470452226794,127330109584904620079197359237460390923902587886255877759152411346691688271713622662486773,2297888753102746234897924627190,36602375751210209680120,33945143977044304173817,270824768637645866464058106,37488324131594596031230,231612230515204226285530947875172211405835268243997787968644772403226459675392,307104349916928658944432898,3549205980934085379,3927605124642085636,35568511223815076059911,231611567853200057569757827358202796604778293781228525195578600784569161390856,35421856282648058960649,3451281297096620918412291049034772162540066693368276405532011948579596,231612340943157296881809137540261783692533195086951553258674011118709540559630,231612120087267616360065402394470467855445847780949351803521273313306170268431,231611567192600728073285535938091856326885241059260502999406593256222704442128,1897361964405608532165961500717686100734052370004036313439337583226265437643643665,459410703171512495842433810,295004614078322860752018195,272039746358481350119562004,231611567934078254276192236392273315766846523894752534163193930113877277580053,297430878387744801109089046,1238086335986419210539542813463,291385954105702490733386522,2535609513881102575493447621403,309522645521233511772429084,459410555597559907776633629,259946208121428378947197728,279289021235282238562310945,291384329711228145885453092,454574999820965605759785765,2951402603913293970901254085414,10385831803403870950976639739403047,2268178192159897108293098445608,1238086335987392001253194373929,3367343204443599790203704843050,4209143639198070324804252408619,3525793483957514632296224037676,2812711000024906160495431031597,231611567300447097563709016687143710469164990453501104242046132291058432645936,4129922732009214690340228733745,3783298311641415384663353432882,2812711000024906160493820418867,10385752507535755295982424511912757,8600633083084024112648552952437558,127329805991012641278864054077826315735040705638331405343429099644161517229138939757894455,10304702164991478743359784409111352,20608176124192823071773857920719673,1897361962859253315503020695550823585363047160587253607201487699396025543438539578,9087618921352024811390322480585531,10304702164991035931339861804751676,84415876746671973370733302711711669053,85080409535713575534448336886492699454,249923746626636680276808656936198347583,85080734083947566003203784101304638272,80427868191265308566993721445680716610,70456386216586847059251190246918003523,696981374102783355927101626057038639700804,117291216067192362033123066158960285928893368703813,3179183572322485750752964516678,127329806013242912277408662343302346857581628173190720756354145667013473483156129118591820,691534197289090745501036469582223857687373,2228535088418015971499210840911,309522350283243140362935120,2535607095586705494857716996945,85075865770822369042751486915555171169,696982703249431572997200601909908598987620,2535609513881102575485661977445,46773717442707827685608928247306965964944897678183,1881890118967272017599482239848,3179184782133857213492353768299,696982703574187846202461666431055875578733,691534862065506381993547226121776928299887,37488324114002409986936,3109858921414614328486222699385,37191734672094975073146,2080014525801965732132583763304575209905019,37488252056408372059004,461847149182795861154798462,2416730997464690779602815687551,193451598099274489729489792,231611567691423921718007925802867150042511459704129793442116605049302942653313,28272896440117972473304254665311162528786931231003500277936774902824475522,35420847467519326854020,307104350925728376260303750,307092543171918399801236359,37340497948865331534728,3783299521305050677263940295561,249914336579042638434544783683321863050,309522350535468904187861899,10304702164991035156725125017770892,28272896440117972473304254665311162528786931231003500277936774902824475534,19797890041790804217986280237177745,299839283726515924628970387,34536502762275232357268,35420883443539787684761,1822460533715320677875035839386,1897361963301234723950620797916015348033733021847588572599869670577896833074240412,296213834703536110908840862,1043085770860522997179234753888233326838634036144496428999490658431537361526039799214858214305,1822466577016127052733388954530,15543189186171188234465498863124485988567287613685142197983804227029182213168902871973,1897366487754855860136614255608499865987214679443077594477334838602157961685932967,37340209683300512242601,1842265156787323341012868406186,2535609513438380704520614157227,285340734711847580704873388,3763488852275622205095306238893,23041778062448813961316353404705710,2030464684493664487332731296688,309522645611292308568742833,2436525943521749829174854392754,2387025266911683102404143881139,276871169560024181851691956,24339485790008722218605243905121205,2535592586705766480247299546039,305885979580635433348996024,270826097595949486737202106,2386996251363792715008245799867,309522645737434879845342140,275666375576769522827926462,696978715322085037745663862721507178322879,16771401888260292861150222961879115174906698694,32322569069099636366279,2047307549851606683909311738355254868843466,33059411971728812841935,37488252021223999970260,25680894486230087539673,35421784130494945860571,3179155757435102593695609920477,35420883496316345818081,24502408684908899884795727566805986,2307781386147956292213910674404,291385954105731089848114151,2971186667866800910915966475248,2535609513438380717723344641009,691536855745240799462661935156830297037811,85080734143406172115689785660422921206,85080896432393562271902303833058974713,297422760703314519340653563,1897366487754855871656753609831676234583846116207308292409401357718755421853752317,18498547963760391418614599689313279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 456487856690109437487710080762517538450444489842312674190224058753244081081099760269599723912743590945441673658550719440289363642829352400429828854426235974455062148239606519363402436625094928534541994069975215273893577971989592369919992556290966871541807129945485921036658974008597025935784277253854901433922857450532359506357322096672203384801250146118573447016773683984469543356486795093193857800515180421059615217232739743473421078526456425129624588547543182445355116031205244456842337216320105165840828465407254314125076561083288135472774136094212987355050613400249427671263203349971569563765639568302115542414727680396709461486675189354455817571999938641953877311332771494736570788402077318943880737539577257648260101281628958159869295734379930684213664484345988290697739961491568256763606006992398039351410772200649509904001071656850436864765571377834083618579358636717887688066337973546037009592105639774194243484123984131692289333463624844125197569810541492452402660513872991412677763701995579425746381976452406770759743977236888164034495563134671639966218852284363117354623603843455585274591815318124903728486113993953421249578001869811781811474112934307285312415459618244268661355356267752838940148391843807400782889641847834483535213008568355000738322583223151984000990096409338189842518184210147786912734662131848542975699082540837861258277028599750313756331203008528955738840762115565890265991377722977343511359147812050778533591130390590304049749094646388153524067853991964727912366739168811745767589651142075414654962979049439528654607287859788324989756412811740814806988425304000124957955636884272800467489169829563337295050573987191352227644669507333633153480740564942663657862816042812908589100238233248387741846483995434801758743657703763697336614154243291942651115530277629059355349029829468849260222648664314177813682528252166227071001191445278257553682798476848842548478736117338065692996895763138351312089587644521886381797319489552996054512105853525656096171048455888467627021427010515351382153596612008130256781678936837920065172602236296093414597161797393282933402282736560692738181102131193139453008693136377984921238863335010921056373233347307267853245735026394965372633578843890225015412699802545090260173071970238820582628403029631643847578986124595510098277196806805321984832279660857179937998966672224569603143387828213785747480113939765409358104989155348409758930587325826301685746435235273900372625041833348033268650944541999173175976675371257230745956538651591949518334296164578383299223477574724949443182040209769899201929392214999383164589443858127916492938412584769432930503072030874968954616500054229612100955160598629073684368430206275644850307603856735338509639364147807239347252623360976600048356516386709032884858783223036960763258670972498393579500781434403786085519222296790775625953013751071005811943349732358104509852053616155829234781817168766387377135365541099923248834535010807548068007358454915345774269542219373557719646448236046841062235990301979640239401176907890117031462563673355687885379199513934173319200155070097801434962970450997181071518840690877725367392627567211401401466140618314573622267305115507067089859218833161216288002961077163160863916478423385398671338493760872895512247722780639766479888603755581123408838539608846219454643654811901538168811850878329253950629717669704242638389192482210945248984949652171065589478598772412545910549491310513118822237962794179954011001330305298041147314005051337379255585468083732676445460422514367559978862157911702603143214820993689843675040784391559394266734168193994256497202362033445631264734282579996415918226622778510931949801237154537758359528469882810161740633027952177984603746150391361651215860370343842418008689116211931749085440298605556050951380561068341035111866958504600086208497215070859453111060094945546310168077400950509377820188309927175705671017415363004744030460961893615501839588)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080896353161765453817461689413966849,2436547711122496689609221282823,74445774203719413442108641271005518858,276871759909884336914471951,696981373372557189079511717144487114218513,696941492394576843567900640826228040211476,1393966071762472687780312526587237726493806,309522645521213707139390662,309522350535468914121022673,3763488853161210035821708483794,4278471909355921905637561998548,309522350535444721643166933,98525420762,5665048118934303091013600385909335955056303323,51428098933348371362869308128984317993125216760110530601262395,127330231016538105756435395092536086195973136410162054722603701589621844304648142635048253,459410260377623521054334271,276871169560024183193869632,162184639830051325739460424228714716481,1897361959325262619950493366507747136576115945136577830018340868789928789541821762,1897366487754950246279026536264739743941739895375756630833163957614233883421613380,31073909396492041102154636983475525,433460551232746774340075690165090917088585749989987001781353545844553389602418787372599534956310560017110744697019723,291385953727318742602653005,307093872184388361979370831,19797969280835569518415182232165712,85080409377227021309897257387905949014,388082750513678801395588441,5397411977224071864475331841225215413584829790,1897367392380431659184734833539920150562851043958988793096050826543100746831666528,3723878398533872686337485446498,70511664970919684517357372668566515339206536627220456187043180,309522645737417289002294637,15543189210600941440113361298886791931370905705525430629630698039419269219117662379376,134471443490243762224105332146567265596027457281394,3109815400085126236027799543155,3109815400085126236027799641460,3119687488328099291270843735413,2822581878899608025295053921654,127329805627843412513350459918658684823012588481352743905894288151370981348928987026627961,1812555803146926324958976580986,3783299521305122741461758975356,4169507788863406813614908382589,4209143639198070324807473798526,102809329023410585823691259008727222888345589507683965389224849225748356798767431596425125360419609983,28883300214535330769677722660806016,2535592586705838537842411216257,25962128096456822802554302876917123,307088411101245885639859588,19797969284462789789188843414658437,191031531319292801675959686,270822702007711306288635271,127329805776060905460800182505266169116208896782295819592503563646952393763745751996964234,25962128096456822802567500238167435,3723878398533530359980925164940,23204007592449162097017086804532621,3109849250008075445639591140750,2080014525801965701904715870424972638723473,305892768721132859352685971,30505942506474107692912768907484564,30992789678531417924047163402198423,15543226267687779260172206575841820230008649050640802185634833115964007684428660645272,691534196071829228825699819867817424887193,2436495720228649482054496198042,284124281611710407660215708,127329805627843412513350459918658684811038505254457549099400968796461846748447578498669983,355546171882833196779996423397760517308964098950053195261338839885142080757152,351927669094167065673009830116239020188549411929251927635105790384894795455905,362783177460165458993969609960803511549793472991655730513804938885636651359650,369115557340331188431196148203466131510546426723789606313157548227869610515875,358260048974332795110236368358901640149302365661385803434458399727127754612132,362783177460165458993969609960803511549820724437387387967249711602436861238693,366401680248831590100956203242325008670235411458188655593482761102684146539942,351927669094167065673009830116239020188576663374983585088550563101695005334951,355546171882833196779996423397760517308991350395784852714783612601942290636200,370020183037497721207942796523846505790622847033258265766271037886131221962153,359164674671499327886983016679282014429378785970854462887571889385389366058410,2934866321197734257543056329596122236103101320363412259066382662263159992880111019,19489294687097786527825228607933810920714312546366617861967896687877090844905585188268,355546171882833196779996423397760517309003979359967579271848990763885280533933,127329805627843412513350459918658684823012588169131414779726698692568009503364266988805550,3031205339443181332135467389123350575436978367533883586042025728535700370807266735,15543189163555104066571101064289390239377343068998149692111080965184384537632418209200,127329805627843412513350459918658684823016973209315746073041531594483754918928219101142449,1043085767703293235309366967653651946536054645426100942107298284573561755829210290846251031986,295009779797226828402892212,84415795379334564111387180996718665141,19797493857452180357076884233919931,1043085767703293235309366967653651946585100484659832531441349158263351432520374653667411959229,25475914766626949163748141673913790,295012731564438624505470412,56377825827973983313357,231612120087265963422684010670223442221972115249347257025095752998692710161890,290168910709783553533025764,15543189201549825086296555866901155168092223760630314093275522896433859666238947991013,299840317266700586930937319,218841106670827722264288745,2535609513881012422126838652395,25962752060549764244564007510253037,15543226267688441976053479480476406804847386420371910501746309822307599121400671935997,20609433975254674142267601076559359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 661644593668588154424672876442222119778314263868160680462867270734789438928648722703694011511201132800129501135028279852350008874540037049221493261863961472656392817663417687427665632091265888554689270598976971172145433795616169391808450904228457621762538424934831705364402705238774055170684259674726361744805204459385642289223327625694053630526715983537578437589090386319787796580913550462403185251808981652011117879934836117186864922784089008103219516018827507637384002091033957607760973530821953562768906203519495347747028471884165482799685743138467808638639156418192579535033416146442617267499430759388871627903807595654236087081848117585629169838974548238389908336333764379029725034807063641249680492379993671347192305386409666703720164789085981598840687800989849458840469395833206166159420731349046261395537357696835252875076909529712761257222229117794924597374235067505183584804507747500910517552514219214949482972294764674866851650181040784536005206988460782387060165047168336885071182471752801113653010069027421083135005643213804348869292322867916072215371558139192182536642494616418402801785580232132520811152956345868911976969562153915939322283192520958831613659459067977367956501147924108070439288571725986583385203065814090348898899088973424397049258127380314738580605370947587143259793889526781902708204856645325977501143871742918837272292144475098851667446711559112416320554683272120239517190978762616125191444617449705932558971732347723035676413308298304842401081880845185252099213032988123046086177525296095645743422242135015332721011343275024330197098971567727287867011423384396391422834107885518181124419935194253860248452120121841104657717827149393194831027992531404342639955571779777039333840816002999204528459679039493893228518945598435657742984781141859245022837541602078016545809882256895753202986812243558689651390251184112777475589209506438680951893098623280006783575031707174375911947993920637573009499307458902696060238923684886251087490150525157167329705479624200464733192592789959796950530351908586132055741237455318105261366207966303351544706757059257050134224026769534643883686402342433264275479035485326946295671293051734742648840215930451159389026683830295300087481505538635208380230078781583355799219850484135005393350696741644652625177503769590972913539316831816113254932448264246243311351212299103949985637577656100284850215835689769481007507846532543919140610407703461555065146317311007509680944209146486880832057639765565574747925598436557874600559706104466628716800050918250126137836746416396103211166073137569812565120894843007060837181821944215557151852747603724311649309539397785017723139525303118602137548784343129732434440157224432981412934207618096251536923604646150727737084616681801693537819894796910001058224291840134060285467563941479927889476499846273793882245995508294241103022010489619342468890526699943720309941253258076928631540570047934042324374526791552646272439226833545365268047311599368287348636431394355682036841670348244881036077184306326308133305648734404953657431976909880620513598339159574077907888730793039901864021760516076945286717244822686201101509239845180362579424002865789957483458449636482948743022241601707072203864210965528105986602432675656737969155414950826679439875661710598243018676048228536098719849358576290)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [227304768017763045266857485,26043881727983313431868128942267924,308303093241988962637880853,285334240449001960394366492,696978715322273227601225777172449145658910,25962752079892577412450068075093535,15543189197934966473624715123685638687564380841170672894673244154814635005032618958386,2416686261453242200233012403763,19878583880573357099700322149080634,33059159596418252840530,297429254335577019732663891,1822460534305670535827316448852,3451289535869150808791577975008240971296491319494128881652914740698709,31732093114755835895382,2386991416988733892787251748440,127329805627843412513350459918658684805044520950659552437832107933300914082854596836990556,10714353062808517925247840111974313476750627820928826994912395612993257759562604297449609181208165,10385792160306032874743317551554151,28558900518836120564490359022722665,1043085770010242191221319988136362570023309430728305897620138431851294026038772780598601621099,8544958609025378183654334199018716746425388411529543063953831189381316199493248681172261776072307,2535609513881012426525422100084,1822468996195931855299094814325,1897361963853104789440861880938434543203820904178152617987801907756259366111452791,25962682755250377431154673724137080,25962128096456822802567497016450682,18255842529252478087832706872778366,3406927059013178483147046395519,84415876746691316183847136778507492992,4090442841961538353041260879489,309522645737393088470425218,104509320682410539122826631718275898263069758987907,2129479336930903436314551295621,513810151120622790387408520,27156904261108635737738,309522350427382523064327820,1043085767703293235309366967653651945972036417433846908674075952057687188792317418511349718669,37193104151254522699409,1897361963301167315854019629558407961968987755150288386254590024096489245655342738,25962752079892577376412467714367123,231611567839646030504938252678231656588469770696332441275541013219642828562071,85080734133488140559410610212701118113,28272896385815518563633488274272689266237801627556858781460268925200539299,3763492480381300654490329718436,231611567704900604645389128957737805858430481149521640437674444536089553051301,2416677798529620899475105619623,19428586284221033089476515522401129140154841134882940866416737045067801098522198974120,15543189163555104066572746971194289589915309806861898123050094503136911872490833092267,1897361958441785164376556026757115428456458716657946548205744124053551964509609645,15543189163555104066571101064362959019786115606704519003807238684987138142359727808181,31436566948994058133176,696981374102753636903678039636835883294394,1792741509553738363145053380287,2297839180797813474023931682499,696981374102545643634264981916586035650244,212792345033652725940264646,696981371100481599439300342064004983594695,304676020545159097721560776,3763488853161210035821440048847,1043085767703293235309366967653651946438004863825718229395032129092882758117079407772622331600,304682955638128525574446801,2228560480287986919146734952147,37193103907133142900437,3763492480381408787072150281942,257527913670236370182446809,43843344076110757798703981528232667777023777584332820177011797674929823451,3773396000105017661556276895457,696967412583883564673603673563082477543138,195471102999503289341567556508199229833384103513513551864757349451942465414494499426442983,24096770406034376672878052190068459,127329805627845221985641119297541962148992454100468275254072281086683887594798359210008304,2416744297419774144190507032305,473913090099949039000690418,127329805627843412513350459918658684823014781179888985092527679574827481306546599600496371,15543189163555324949419081945500769708854316921821981624049049455656758962870543097590,1043085770131940625057911678782318179018868569656869779622316618481570001827256698723413958392,15543189203363494151016554211698982631866692870753868067727128925440090232763039260414,231612230515135109067664405593462495530991728697480996607212561337171456204544,11240915093636298879457312922622779525890449156,15543233678381048291749091001486546571037117114160645733971900035190381221869094084483,2307781390870665064049204207492,30506011848044368562140501685608399,1897361963742973407305551517377219786439514015772737479607755165095041544380915678,760353545391744088907459422543486309284549383584391143,760327600392498901548834520767498355612612069139685357,70000301120715223688242115085946131771296182265173693328404515759441304664435574804748835618506579967]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 578939502176174425248000487726728609223673209330069397185970508661190664849973132258561214618663048710160424912274941886577961737264251363102336685166491224686984578929779715607300557801267189855753622473826443149134197858745254718327463704740110515559381096518219916272590411630060550862801364517038896144180925758322606027386817485619961722782282413181622202672937736270525458369155504798390198808462401123753361572159099831830208196925403248975245056012147007499384711046264673046947661276302859856310651760322427654456662843193042085886076245540612949722502226252954830447217730145012037688295349054552473210772157327086917481121442721007911925657159698831622275824696413201842142452509516636602522883007942980567769472323983524496839583108558882927866815124247144647996562116334241177063514740308009364585141936379309226081965384208864959845482106534285352601687480792568510335758059581315350479526307792281990542876359450924730106884127249588203210242066386704310180703244866542695633430603356246990864645375824502271583218848634339048126933634879989404329503585049646675611847492604238653806998021305374496288624191461538857052517442605135966437624190338089705720348307825341322955753603789471378131830612882493565654810919327296214062148845385955652992044945864037641089598950688900181806419134206557356582179576220493135561911844841758892672052435138054195801061157461130214966712718899994379553394057038549084976762129551071744608079451160544629400530950789371741400601113665536002791387694033230292988600103247511376135575687152404373837785595257366747713868070101893749164749043220753900679909729743750311375745019838128158475054478256193498856148770062537195824245617728164585159213252820183880586345350486306473196747304172517442890687575139285732976249455834070171497790788494664365531891712054084272264370628482841687408937943469800661384110520074455444977454395131307394948730215811354962679429788397226485323782051046121077257405963650646366268136177141759568259377093036508702170847828361569147029523653389635034965147778418194797803634304796968648908737062384399326274446474528638307413623307152028467857970670758878914909382372375992483316718725220107410629028624295527883357836530501618022170287797487821557259518731659464616255557954873476003920418787205944779464846764786081828346109414610096443806889173445590499614827730024282683860418033791655097614998588189328002170203168158938863592741579849850542506502807978517472374459187048001875873105451652558264858224733565511056176092029091303110144639889980283439432804518114836232583366761659571590192366138441892581325430607247420813196528025683577424391943138795428362698072079482673806205305436574311928511221101655641680489420981584510542528447169510919612715019255829801011984564700862436168418499430312821919092326608683004083798655534194547344456175617408955214673387573069636322989704969552537794957086206221684045045762615200493872338837529448737879319365555824803719713289059256029110657318816222767092396731142513629557147990929745171241440089870247175319668074738779760140889049984975631186188323893885043538457533038212388943404280296309283601049221379911981776834287453427234696)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [297422908529473087269969929,10680978265375167738193340918893381512004377723512209591794161770708627906456377195179636664737809,31436548934595548848177,1043085767703293235309366967653651946609668316589039376117500126612306325083046848844113289334,28272896464809379090451471766490039027325612175305151199797044790770442371,1043087760396339308555494762551138557885755620700997459982782454627759380518916045168844906631,38483145924885515942618680936608326980641513332287162821177503708099862918361023352469640408646878145964764209295,1043085770678034621114442079087172175394306840028593539133320456540490429382169418765043671185,1043085770981939763135284141518007395537358758957753920096446459453176155330292021552210682003,15543189213315370765645959810035157654316756454122973230153176840379596576228849393816,1043085770374492606704171898272740905377864154161842308237631121138106854172946691410271051930,573444107485977770222463099096241602103440917412145298531168115396297931418514235497066448693884938526895,5709671392055145262606748402170314427034280113,8544958633396766565123611882170476778477419107444258661572478394072591955406109729103189751275699,30992789678531565876379096182628532,15543189197934966473624715123685638687564336239680275833308118839606693201919291072694,15543189197933641338326131335438451214438645229986666339058974047207084152416975626424,6228816243121226863909629223116287410403103902066188361919,4107749086650343621,90622557814575812032806228061316207341249177231561,231611567192600728073285535939188250180164006931298777637445250786336307060952,24015472387221949565587707439227098,307091953200501355758264539,252573928226992393678359785033706676444,36306507388855989280989,696982703574168036743981461126198185697505,1043085770860522997179234753888233327059313394029184424603092630341181883967138232809296928994,252573441607734288093055238079165407546,252573441568105699873661650736127025479,16771543448384361954585081760516164900261470536,15543189207887064348615412691514620058143750000901183714702932362970932509622469042506,1742410557024903292815295184338433521492301,249913362488538367544040993772942074191,1742414544708890647563799339475152421003620,272039745962226158515560807,16771489008522971760387644430918588708094222696,3783299521305122723869572932008,139218781199998666204364634943507388860629688000968,855685300840944619018766642436154441465356925533290943834252535825706244457078054259850647900751320228304,15543189203359076480629621420394487732929262416906777927418227286460587898712703803857,256317954652655673729917395,6899417279363313820202424678805450013911671357854012876460303785779096071175469828046756856440668687316492757,1043085767703293235309366967653651946437962952342729158861771578303596653658883177626931962326,127329805953946502993365918802906347407206165140725818000254431709177194683227019607450103,249905167870109046894199469206601998840,24738339523152042928119606765305584007585779386804504720208599278238474751]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16773254348119527826740041276145079502324580205457876339164337484571904646773118691612451573998240663550256390287412630082346487615611152556282595991421153099296108098085076928557836725562932757613281096791893182016961997818550126873890860672050120764280044254593995715554572571680318231331766983776213890275861520765176049957432155079407842210875739060801206843508687855809143941722237970138898777325904196432662220199406429568010578726057117614270384596880511944061198216499064410696676719563429587711214318321033580448983878343118175373652927885235429218934892234776600914183221977915018102170543787380521138983200590169058776504113296627786453833264099813210807260944474791678970691445951241235245967286223089253809270435964403602615068388013127949898008645680591321424251952262049365226851306609399186173654330564801158719948028920503307168558316866907425434803608382551184222848803956295381753562509285974295826229654077189139690278679366139374921142730206895765571211559237396427385421233029921692085295206022615170972754109129456589553839666296683129344714061891577666373465136897735053965008461070735786295605474791365540685189944024439048234274707652014470475294120082521443227944196166993442246426863415704486601274236283057238902017648667883630457088887225062958797058294238679828421478408375018136854347219057144067525720216858635126699712380439185212220589794058632307981240869824155479259573797980562287692395582216370765458261248439661155800057222375586415284022224095590081194774071382576689607148604048279321975119853318171744488772591710006455967559301508622499204879617897045114994603566221126495764346254544359737493592114994653741380395026004586870909836125357484274724776625325873824730465827557092812334269966557236950025483893067624572594709516113745535711703121547063757370953559389703663012081085041798970990491798482570258142619043638390435911054750459972385061691383476135976524695513390867123848768306576249376713630313716584886341338770092450697971071462149767984698771271176778644512561864446390916793528486955083810641752732143774741731370895672146913404181310425804818113148220045889162067557002939563358943646198081907679749788612476368714006713327912892751134898745111451024788950615057176567114314221722416122862727637641003991545088474577515843300125735713833736803795640294641748640063820488409773338889478508401820485554813909418195463603604196668771140621072021339663708498424751000124709700699052608969522906699468234426778212520442752631724581658238810107896623267576801021849840576762480058144345235500462709791585006180655117627756353793299589148488333817065650115179791862588572792620331734687458778071767966864353358599047613540549983060282466958707014993235566875439098821820906427571803982582236099122646651644780827979066039769717548444813894336236477966320414574736850693199348912728279312296819511655651239927751618055208530189274905325364145169149078093238059473605265076532613992114746797653984641399631291506113378174035592323548995797796)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [696982703574217560394166525177855936832024,573442465178713277075425736772495995563409121852779979156062889055968313500169893772876124425885034160673,257528356446190115055903287,257528208872217734170649144,297423793973223808626893381,72450228210301701258760147431847207498,297422760919513692418056779,15543233678382263430471855235136207548965284170145761840530341740672285755825611252314,127329805991010831143938345549621520622243451732297940645684140030354981648975161052799579,8544958609025378183654334199018716746626402849497776346146098024711210548607843067597923745178207,127329805627843412513350459918658684888875526927378421216864993221890641509434007565017707,473914123135642561435083372,2456294297195490271577985262267,2525653999425228377071870550716,3451281305934878247538759903444313067368413734824957209908891318395684,2228552017807249618943146271525,37783526016212301488935,459410260377588336681722664,15543189197934635486379229775270355922181887907575463165598623247757245005042425963307,18256347675284002096995674394075948,2535609512109836822241314644782,309522645521220304209158964,31436512846421143692085,20771683421107681580627747781255991,696967412583883564672570601847360093463352,3451289535868390691003308494134495231171024766139053987048311674020666,3451289535869273408434847246116909639058663344228818380782689428874043,3451289535868979169291000995456104836429450484865563582871230177256252,3451289535869126288862924120786507237744056914547190981826959803065149,33207976850400554951486,35126762546024131371839,31731696813386354172736,305885979562621037255631681,305885979580635435764917058,27747164064665387049795,309522645737428272843039556,26714002272551601185605,26714002272551601185606,34831578539479455081287,1238086334215693915647080964936,276877220524476501689410377,272037974534283957713118026,259946208121448173377921867,3783298311493408974358457590604,231611567785787025861086380561329096920042450579869186556257606360320397189965,221258367852090647583957838,259946060457416992473523023,295004613916182279050863440,15543189207887285312344874458126255936010841349412436272318857639410601437318293136209,1257898213499882300444222694226,231611567731842445740114830999490930058096830935692495838848867124455431643987,84415795349599824209405889647301927764,2535607094258377719380438393685,3723869934872273547237672100694,25962742176372263129407868882101079,3723877190198438989235613901656,1897361962638383952432389079033014064262529935301106730842149735215180033622451033,10385792179652536075982462998848346,10385831759876785952599403114963803,3783299521305104720459468743516,10304702158946406058651975116923741,10142413171556249846133802480870238,8276074915343750101992632363328351,10385831803404314033122381105374048,84416120105873029470470410794578518881,127329805909453392483071287614302071536048514493201403518083304669337232631157649367278434,83086648671663730686843616574586233699,15543189163555104066571101064289390244127669290876726738971527767701424913550852432742,658865096222756314784053004264524372419432,28272896385815518563633488274317345204472269931377537693645551143752737642,28272896440119780376689748051710005202152906022608246831387933001326175084,10304702158946406004602183056008046,15543189201552696428466268512228273692908315224312058057899530191980342727529622053744,658863766750985335018813778370789190312817,127329805627843412513350459918658684885881640644845622603345118854493190985926809985393522,166173459780906357072363864557716841331,309519988901836724865344373,127329805983560329374070804704305374251781282123083694759348374177715987725660604917228407,127329805990971023306141889192496044982164801621903472722694261753115371772728492633793401,3723985993964926137242087629696,1897361958441785164376355110386888457668953045120432071095212662192975507249603458,187009080123758159714029479595698259666309909535640391468018206919226150072954592508683141,298637885547795384210629523,1897367392380647338758072038658277486594371444793694722822567454996673325077275629,76734430544409790058003468433990717315016251138179983305024495,2169089789344289188200529372144,1043088755042767616925533952505809630607807099547654508075617254951077741723123114462675903481,1897361963742649887945545709699683781634005354512631192642093566760366501799044092,573442466780719851298747587329676590850394746429370727432433144210073187946064810216674671450274531288063]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 370031663244154585601505782416003077774794165718473782886596109395450746810874259385826995861113904199635666034719389577388073976301592752051481499093197704014445537795306488860855977529752297440586936428853526607721095964746811958675823409909842065165820418604175852724062841586769811770908754900560433378130817621590014736887951073354489116629709840818078947621275061485069222696227275560682580182322673417919568012275713727020545036083837182671990737696027751145554605406053249471437709888190448127289441126151928951519795104457491384308584790574191527479736440990677387710812828439658588115551060904917908256012044678190305096466466903670423867505048352030437688932255289528036664686869221562346845760626105018701541773536173853450408362400739449866494901447266573132391356025552909282655485901902491233536377776066290394283070929357233762135757330982833252809107571037052890021081992465629709540030796077835799983320248831071640820614870200496288854966830027737786588623039434327066821375929388094496575772165372830274994542335074096079868749911899148503054444737204567769933898595622753574565515341626421933693190880172719761335712797876047718853356569620094779321707988420520102504134353841148722278379923896419940538324577217127730351395097263995312985532740954947528606419788147172109130945286100336814243742942577690889532718528205912860281433882636681300231645359037859785152943220252742887380955894956219716982154460987444792049479937374241574043724382614845446028431699567570077431877948222651831718401434756370275406382767327843746751891013483607557293333772700635765171946203902429065760769847037712832708316166117743766349490664772996631182441060587730747245698503300496147708112822241267091715470150285148859003236960144773785633411129766103260230937487524052915645347452655493469176957827356495343448428584331103741651972352543892518439781431491354172332831927881312855119349328346792311015781023763207369275874070230809858184828689022605538685026795897860956316390906237557365979734856591263155546720845583275848284590018256417527802714455222855588189701575311268723301410159290898663131474852653638771878961745679272668057799384914291363982310723949981249391242943558809351606625749874143035446667358310705621447913406531644473339311052941057170353129128939297668064811698547696814424405198593999045665054744740608160477064247914781324010539588578393574777349370075785284747574027276464467077010683854722621169491559077541686640683956737100592925824553937497120630632113917266755406319126448659858390103705235676384807362655406984910736017116281439478436304829459047063343723271436800258737539762716719840395672564667019291622243007186066805237626081013173794926803605828864600488899276085938635227385335767310607573089406357731943189967250623312397104764803676871285256511128893174644757146547068434725955622969140427736285777048616378213026147164226039267850729725530398912048468320373830373643321391374603757844589923057511574571554101208606260244099952091053601133042735084182819178270784953614774078696094811060977685349791103006484649061975248375414710925327398221530709478340144229867518892722632077241196336306611253855324211587369079804553232561702095583256030972071642638995923123397532500640448)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3179155757435102593695609005094,4468072241212073000,29856974733472189105285962174604331,2476177510334555939558418129964,127330170293307503127244121621679738839257871690753393644051562417603798961055905262511215,110348280337824833009084591246181799307020939502706,309522350535431527503635571,309522350427358332196889717,276871759891869938404861046,3109852884902137712962876286071,696978714916565619242009948898823781753978,3451289535868071919957456091603168992389263876916868370068636557026461,231612340943145772122115718260834477330207037418643411889499037703728693945519,421298986461989858204625372203938458643014409993491640725248320723,80427868191265308566957683848541906134,3723878398533872721526152504536,276871759909884330202277082,2535573241235889101223127459036,295005647204103772118820061,295005056854223827994551520,1633520203991243121337608804042063056119015,24339961226686310358480019850044650,222469359995307095705199851,70455412472758985807693058785398695148,24501764890804263564517568699376878,30911659965154702896475840699180271,2416686261748444148607893677296,290167877674017455007474933,307098446130153936842040566,252573928226992393530623672071119348984,24339485793635942417332289520444665,1822459324789465032247671530749,15543189207884634435099540528672181694717450860463827914934725241581125619461716354303,127329805990990925292335436010882512443125357448930562662345196770985015371255714532992256,15543241089070563164283564702071867809983579255886853804368722392805886166208332342535,257528946796050267701945609,127329805627843412513350459918658684775117717922897522762487752987434843544606095544821003,24339961226687048228242968230929676,257528356446190116398081293,10304702155312102238147425015866638,231611567691366323835609733807562939838057718032336109920427814431629199189264,2080014525801965721247528984259043729515794,127329805627843412513350459918658684775117717922897522762487752987434843544606097423934740,19797929612346304102956218670294295,3783299521305122776650426033436,24339961177118580614634365438305565,33507798548936882687172607150040356,2080014525801965701908995551081076813112614,1897361962638383952432389079033014064262529935301106621901008426462486584150107432,2812779912781481237435019470121,127329806013236579566258160168774420448398228446349418527857392696963353639258525755417898,3138889131154653661585979077023686343558736944697031468342,10304662541230845087937840918242617,328834907061401578908132671,231611567704900599623094724471653084271614793534282977437162474163393224680770,231611567192600728073285535938091856326885241302629530204125382171467752940867,164837902514425816809716823823899600198,1897361964184375134113475367418399377412687086477869930505148482312864568970224977,15543233678380385724099799107362952834474740036580611693725089212128662762503113975123,222469359995293901565764948,15543241089076526677556012445585294785679738139108217429015440278812239231771061691733,2297888753102746234881818404182,252573441607618231214372233678394139992,261154690966963866065610075,1043085767703293235309366967658589063496399742069495682581776970830407054407776555570287256924,2228553225847589487036609439069,15543241090885999237855996618662696771541310381266394381952915229358237211717297677662,1897367392932881486954218757817179550882689359587868732551300821893557976807941472,4558181610442859874,25475964284228668315058909844972899,2505862679259589916954194650469,19797929608717460338546900405560681,2387025266911773189790659454314,37192959791947214529900,23041778053986332737620790573933933,2386991415808124235677608486254,305893801810869588326655343,299847254161127448518894961,6899417279363313820202424678805450013911671357854013048123753990580287776895903382365040036390415572337370483,3723878398533872699523302991220,304682957223349409549297014,10304702164991035066639934303806839,24339961226686310160317237124539768,167502525319324692124102191981284435323,297423793973223811311674755,1897361963080257526031642056102436649397868871397221815976734026357712260202145156,1043089252365959596929771803442942349653700831753495293445201804686998126790854530293614683529,276877220794718876200478090,297423793991242609478182283,231611567192600728073285535942842450288395228266987640074866872623210649527692,28272990837777912318931274969428258304953332548117142745042463615475426782,207956492793932798521288160,166173459780901520631125590891297842658,1043085770678375546499841510352020030856525389751157137974170860233828951938261647185618576867,28272896438472467915983048623156182455199753596068524009499411958685672949,114733454310287781233566183637665365503833002550776,3451281303524471181150274490131369928613251098850974923025802295420411,18174851567929188731529651846817276,163513218402439644116439707913236260349,56520026352554110244379371911411141682561097128632271855915785191622539520369866357835390588395730823494836856319]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1409574940533884008263172892301618927673863885535575317641982049519809606938221147244189963722777553082610113759152677745334997860235632524464724607298429113134944411566539963746506295729673324838247336887171187161061182625060099459766577177263796663678072077343197318647714806956497482099774799793848202783721148321220242717008890277017467181974936697445064238195110830472815264826527823120880039141328118491216128334584466713502440577042041974720391832093168724529388131601346202320352365537565485890166649200664953166346810934306116928848063423487810024949958033113266324862813732615520024675867294593927224528313566418528388901964517508618120824573701002967352912709153332688817247208314146540236509376047599307134998653155404734744565523815953005325855226733576994762037363022363414633835594206455010542883918024376426011742621207426771292858976815198553505397577179333323910644982043173471116136488621079284603635570168610935170463907294719689612150861990601711495237922395904408135418487482571258368321016068059988001472885572652281353405594027538948851333875158487693817572634348275793792424129232461015435715273420720407786634447992087806228643861453705769145930546239742893041250941023537269879452381174552987822000232656534041696701165793276418447067156403565085965294072531555862350512100551174113293804085632487071377072716991180435728728364418104589250828579117647064217597586648089047928462014342380812126416615498178968320460458502018464454124260741168503186262559049651717540643440198718822362030721902091451027716336054076947328041564784132418494718412255530745239467925996994291480715708379832232821182743556594669618442122094159578861662485265945235331299296272748505004573614706991203996725373510335037889337540042201025905954977272430400267858487651217853827658864791737729524307782500013620646031435609589414973306038370466378912590174038765785639895663194458519725933653211324127626681290772861943113641476010833948287154974276836817289878455557204754815141035426575335504462053670028858324923738819533075367649753678154834598224506840712305194064365957399774936447435356139353906609884776977147439959045829055524209739525610147627625778748606011612876092040385096495248421654234968358785182481388673122712698421408614285926539872556181761413797862787365069449875641254755214203090840812640750787598634902449676177194862951174596075889696745160486288703434204866197203174536356568898050816559789602101802390422299119869911274721066374567636710926570870069122949938965197780671340787731078033169042404101324889618782462024752880080599036688430146566527815865589728775504591850504378700607632389317557462639907742101668492377641871229214060918506647029390152516902980541031324730962038664671898381720289754171778446688251904851122958859481419943880437697337980638568231464204424731588642589433729061486086143851137064026633528529417857247839020521569485382791148586279025411475459090209120861357354037504211484623016626371719872658943329725701301747196429762902749662900085542440525036599305961936019136043078377553877218856181736626001679601179185005907666767821072534353576472502123963963386604108979382607598675592629284397774344290575349086145721987991430469826423280040893063472950746059439403049698933942440892794179081)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309522645683385077314594392,1897361958441785164376355110422810342554108558349081513663896805021185872214533798,31731822944967077963469,309522645467177119419147984,379619974628471217819821777,388082455365773622042765010,213349856354515998466567698872810678013,3451292826877186562369540401541535437048466133162834129623918322821116,304674101200849982505527293,1393966070788362361961092640916121767258111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 240401841826593448571838044270709628282078679063147449681081670282703613720714544198692941900887516753365523629265925437013811454901130280104834592189262378115982854416304319571714199572487028662211348257232112143243746227358000826404529658269675860666687750885838394073285225724063364214980880417406417219128490234296883496745820301467758187013138318929155274553976566792886972288748552589338486144691363967666766536926416756103062674738633293259271940469862460114846230906842235319146927598234946561107648205277158861379073841045467217835165211925879582471198770598250964552476343851540121980508392470689185520618122050375304743074136849429141972717079990220122589725527794589671594414116516132732335239017403142436739853158110732037704000791314884334478574854607654862388460447836585207161960712764446967165649543401820779796355904805020775462963674238805998716450981788042561169631318596269995758883491377720488585017948789272868668792349092765934301873741831179203980705156562629830912653905376331755656210846941853418850815111234499013796612858854764470429323080119991024850005749489282193338262735738068501423645260014682429027994246521129667341608568308448934417305244585559180866552230381728357012766377491785267092021613743435942938912783594892378086088151753191657179967597975752239113287835228908599433843865591994926630126720642796109065200422076349889591659201230963137945899138590737081811413761667985726947007843713856087756169058736947248215384304554623897836895590458406487539439347075262417043161689976220775080139064183398848730593871081009737119065644886907959107672927570727396183478711348252076136059268273822806173456715180735650851485381850901526131934134432842549664132269088130614617665454304090818922477346539384156014622172156660321012177316881681667899929422760687251069096224819509718296775667760568453956761571618612964252304983245466829291303538321336992283357655099055531724674671466229684342771673961290901337342752303772226928877340152452254138622996826374900582113963052687976551078377842092138982833927202761874261229588863695298948989024194938481018246986584601699179024627301411894818846571250040700848164973641838325998674307664159925751729427393177643711543173805120490242714330860099013479447626966505692622028837676565653271082186211526135451662071349057438245157977091627547084697367215675914923405267231850675283262620324766413914817809027213066910473930117664420860350072796783980501951300123980538121411204992118087144239185259859847462743254568568393423262129715632430260803316912301802893842256443234592484684713718206813756996506578059650050547471329266019078291438330598257474551282289772088347383597527010258382957566367136613348343691765267419956494872070508565192931325180166622491359020039813979025789531213254964152996624003630204)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421300393905906562789250537297550712441195015928285674223667423266,696967412583883564673603673563081403017251,275659881097753318085011492,2047347418577496177410013833326671870896166,10385831803403870842890248682514474,355440572648317116497340460,19797969280834093634738913020618797,197400175179536548943342957997673556014,29856974723799454148540266781780016,1350391977078250800161005339436850345191474,3179181154470504221527139690547,1372183345871839920191896355824054595135542,25385314061759374731319,20284846164661863190820631143327801,3179143669062061910571241383995,103902954385802091785877510122286033571022174321228249540103607146910830965788091314183035287294093377,127329805627843412513350459918658684879890214147357060805041342488578303180664122603644996,231611567920606508868045282923443055807681844124176416564771172022441472862277,2971186667128732985183248459847,18499786108131754740537671220308046,696982703249649497591336151901919766653007,2535592584787088871020418607184,3109856503562993133414639052882,231612340983608729186644174837425169529300926318141422287239786577193354569812,1897366487754855866720239422937583024882633371764820777010800504130260207915673690,304674690433802035743041674,83086648750900355681845256570205645029,212686621728792912857010190301151537411,680645160898266666897266232313898584680737,231612340943157294872229332882979035412144071249702658123152351476325691599183,2535573241236033225218302421328,15543241090885999089566412502714463536854999565919106253953253172734607065447855466834,15543189163555104066571101064289390244127669443344495822199531631309799987842300193138,8544987157372083955447788804604481798346605177658669910836114733596839453101870128247236249692617,1897368297006317599646635617903342959565849781866726121666580048333924511618345434,1897368297448150685601233878178243336319470999161628463035386220440491028187621869,6899417279364849166817326674057712871261418482224334016499492874459637246739025963629369975745076335576263153,31072798139262157553260442510595248998762792516350742849550012772102173329358908344352923617056852739261201040700087309511167]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1412254750177083938439880955940862069694842440197165812008225747541493589922709919297719888558699106500340049188550447853380353380385169439986587160781438603841347882024490840085719537324273950297599624003172729206932466369120573002269548451550745730997102748573426440941020456373887468521750649566020780307235236429892309095044607330913373304079834958314010011539968359592400740925888169098581314743503220756570983695633797325680936248257171144805845519960800605635093040630938315786626181019266975996806465433016500036399526749978577150530545331051048597899340332641584991287821373903357931506431816959374278421840556948360432902651572547318002740566540794824770011850277621159000467337816521007591263842643687677679361573396167808144797873571051931011301146147819782588443256001119065239709793202927903036955705816895806051413656912592599410136973870154817057402873252826306527309751382097761819221593338695286762595116343673726925492421830356362089661713697421298176733092574689434398644534901210143580641342719191288425206109281381695347408118955282291958095913050531554430283260664639867133266977489702138330850827157745581999538720848994854033962455088931576490548417442175965201895544027161401306977547229542202365914691607345702070036284425734583126407507104585553582927550835412508022662201880275573962811627458952559729975167310694968563891861752652769720535777058319134520188721619626227838715871836014441217202560790069658661817824598950235303142204845748572849575225726840935008386178082291500233342203173031982604808921862036946407624767772149328287379812270347916494124436936048207037256860250684977216273377919500145182270326756421157401845691392349377583078112921637385233300702017889065915465662696071254734089113261254211602678109181425813817086281808221214094986537204181324111450999401874397116952422024611606645139119473273041902469505109359961158838236580684997885363288321355302062122106775751475018710421606544902822219595865421553818426068329539752873148336486800135882544118921863900944024820410572468145230268569985675361444150530054774464736508880456391632184383598294389305704380051451999077403463335643509616448226923344161452592695694346358428525131562749660593686963049692179041327026375286484665540735414831826928196573634751610067466087307943376807808911081411928761179983858254768155377032286679505805840548996898435387424509478831508272724912131008873943937318417233869177122044748890238473302516577578513150247145212115036110659947810862017992481117560930875243565728393616341770747268502078991978937363459446015510325163467634511088373415289644708378070554069842317764765234924932653591420451709351024976735826959956874952198245605700224912196094386403355370963765834835646704814282783105521278895994259718644924106493171826816557663979886903804570415121367900269526231387401089257274898731333546234929086923314312774135297176544889330988042800134219239487204842467552725704628326384698825741019559552337976580529807456801391588)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28272990837784541036449545326653726857949947429969400373504803793089244027,8544958609025378183654334199018716746023433242060825112348189680250683542522217078699214225976191,87697859835725418411899681256239871095984891505539,1043085769706878035269369732814432805608401594893547747142091914706214218353420761000009706380,28272896385815518563633488274272760044970120638060014657576522537012997005,207953688888859986975140750,15543218856993073775568333539272944760262410484722497144211125081341424663897144470422,15543189210596082057961883835283990637375891495595239294219153551870559639781438827415,231612120087265970051401528940580667701416806061690634991454418376233786977176,291384330431845840590482329,15543189204267346353790444560912176930227625309884854281077216147328411812354533010424,6277823172065447761009831903717899992091426036054476205055]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 463763920379686726773221930236996755310478982460640021662689637798294609753988894752722313748894546971303961354602868935080879489674073843622148271752161737244276543645017858270946040019233461596638084387525088562587702667998950906738623731944132747977594306140584920600633196041922303280769191077793875804774851067745250003737513904305999007792504470814605339968488252675946309171896279242697052362375356186182592524899300611809236260560944847765866025609289565121110964092652611355083272779735795079456968467276074188203639341949209952298490232945944906573074820679102958569633588500748798579680067325036461069335124149137075213820380666019542191472414535149626705994421312684518576795144683771058144900159975575028555747818541263502864381903084412030949333540404920785467043707941677739771808819971053228414835406224831950566508082409990980784919391122991574923302743991661629760562181806712646993456117791882768886547252733180847248834347346255626042414732307569404936051234740781414408020896140042588547711708974573176938801520957963514013777266979844012710869299053858675610902261047067321641469123319554700901460749101971778819233100322008770906590651069726394584514315231413839134956592837353232411248040217348951629235558795574967378286107669629777131115425797074758581948668483497543534691313768736519623231044534741772445150555018393069752964801166247430103475913455988162855684370853011198692079732536509831817956553755214430281468604896351340385179492468111525554097203538431668759401704903052475961872544293575257929809493986615789118490531553031928824312439311632438802781339772918850843612480345007228732214438714596591268560950176743098367015016619819971791043727521004519642784193754793534559745793226940872097095718284561321937466956377082025835289527321377305244069455537777516854637624160368526250310656811156077066320513851805159823271904678384837600345762414577538253967081211337855733486439383251015994919162640564819917421116780452489532952412415104915990496585132027296419068282831592122765136591939381597522613393176050082132318352587685936840794064713033577098398771022093142015446213747865635643084631135405200772236011753502668765136976957633870105529186064052590409899487665878077198524647365503380951575067679941174136228485804295811852524897915549638334888845905862141147067553864430985244832764221598805299835233362290526659150817936782754201264257552702739655379947699538209525167315444052554570725544330440054715531066838267181355122755319288748607619259821573166656799070226269505921319927169233384708370523998363932286352312999657145123740067984023404283025104828896912251383603361237382951184647113069798255739963026347139923675663307897955552818200698769754217712012498418398505622567039072187520881582909291690904658721133968377464)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [84415795537810231953065727845861960890,8544958609025378183654334199018716746626402849497409052703887537125639790651772501631764978150602,257527913670269359289576768,231612230515187766017016755153811379035071720476520039390957706010090573573455,1284127959085864535948227415447436523768090393555316143,11330118039871142568258698216624791912475995597,213351479175060422125433126716311514576,421298986461989858204625372203273601226389761379243528298290916817,92085487135222667055214501431011973842359925976531,15543189163555104066571101064362959019786071005213457003886028993199735304613924875740,8544958609025378183654334199018716745822786647925211197744656496105762867365540083330227680456165,127330048876457407279710561693912071516097205749724801134351110496967636949806745741569511,508589265927392186135650678292515090914046228315819939863914550860001255864748984064165945077458884946698591562968575]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 383006843742144195023458652545481879369772948908305517424046816743036981666100531088105888025301806626241531484929747707454064227945921079234235743926787790017292442017190802764569498421205491833876084084441005908717994048089701369382127776925628109224495965940763321624639417716484706987185146715944870141816513593061661179162194263420834696346918995091737751708019066939874805243645872381635551257093852049980835405262819165505101778836189145390826316995946319067994195733458510418331939261625675160477879265983819343659567085595789788003085161460985296850428537940344258840236438127108845408313296352893929176831341857788594185285864771773507532690273279870331011558352287604873123678453311212561321864361780611118316438678484735908927877620133635008311101359322553573183415051919358492852626581318033513874249984095814323195435166102377120154270889903906970840920098925232350718204745531033651388832227427095756478655905208816700722069937639666832417170043300707626579905928916594915013080011611070531396437175356403068108039267176908944925021507610938998045181248326823408042061493885706923061160482238498232177783596356604252583406451039814191477202156776683266592607589628744554570525547394799143322647453985965056441628311224819014744953462065319707286016307516958896970113115218146134321809111898382438784384666005440186820355883237935435689335995705310770513040862413111946877401088684329150341694395843841743083532914795117544455571241912584640429261116213704141018779757134942478895140393503135565078161964301070221941479690409289755960016333071056228350852663150303569423492223827829234681173451338121072724582298132563411189002697902834427604641300352556916302852276383520693560054578502921986726319970068452536924270364784244728196273834906354465234421737786080174406154150554172409231769491996878315510615298237375359643896915462868678294954646872149094541716024076633296585668545461428139329675153119326094656392172899823410735096477014269020466048195166706916570113824173365474946053181141293162137489242937524837146144014303713752359888845204168874920449061404490833517020161926532585748798785810491245639131350487198913811675404215506684684240045929285763180651127481779901032163435618342667835168035614583540154051457966601787391620809002286912650746550298097658416443025898999975277800326695591033246252202277844042154058238718803467127509171616025696639099479675791914433113040499625576413554169116585987786743016106442056622714219031064154477670725257453768784101831800803312632433016920068471267233674331901477816621200245147690367493126311482956761868183417844931196401121730499730332055957768734330130953108167604165686624792372961006934706847419273815871570077186843921915541075743155907928818926516590577320531334181467732374904793452654317613654926042578833005062642610514722295949656761622946594453361557210795425678076)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28272963877831245168291480302413160385652849679702985687602270675084226057,3109858921414632362672988466867,10714353062808517925247840111974313476750799538244500446447418502791079190344782801031758572891843,281709381649680333206662852,33502710378242754948805,3451289535868979169291000995456104835050216814870392242921287288008514,28272896385815518563633488273425228258317783629258063170445494507085737823,2990938097022022848450652254108,28272963877831245168291480302413067826852608576865200435001312196044238772,28272896385815518563633488273692853555527983438526651579659180076955840437,276871021986040802896424921,15543189163555104066571101064289390244858598711532998487076029075271592104051962261503]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1852967157868102010296961452264981663352630377729267659489585248388992088926949993778109454639838108172009428749538180974684441488914978658710622605435862237187690386633634718375456879607234133603963561475680472397385700734418615123119851441966135071252101571627922419042795209537428775361553210777680402706282993669400455453468873500768541265061003154405663966555808700159014514620432330048844771003631576089121712810548785207324025263250876794104689191939590436847887586629268039757917572857988002161032491358471510930600124948249242651889334112368516070501680199367157153137214226023944018558892638378723488218996465553337580001524256042545002185087942615568494759582586634708539721528516110540577772330778285372672757049831322071483717533714362822096956701132606004815101152924536641769026012399593608793472379598916198483455872499665621114068277330356521615691085887592992414339858094732466591367097143517665704999621184954633963788543101631216331449987158922956875905503744310587948690813424807131579261397397263079119509948698280842380325021225181173201334412835610054539207976039494250467511775405287839907393988803422956945788289025874848101538743645116323690615577822820840463825975992635887472502457853427309181493732072891512504729620588016408976465508323820841621933978557296080517577300519087130142724246376628762629094138106595874287064177501397912114714177995740302548489830935009260399646240076961854144200730743316536902544329092814220235790153848595382553353693815895467378999232095556382275455455458327808918929220161689490874138763581707794294369226752413707309988390960208556337754154253989026795058777730006473622703111779204995212476167925813347445233655215984682925670343469946785474314563402503377940851081547963805573846538199715531154010432821849121546071359593465756146303002691216361647822227936907863510203992074084176425401239467977307822852845162939765434706844131416891343364282655212065112659842137372217222809863636121090217278208506149073393690662159068832050122458304127633602102740418098594130538632216120543121673524299135002693830887755383603173854427013528144292822510333956671110664319698465853576249322175206246857179122142811165806329849172242943935814243277649613634614654369449141294501003137210533712777228837984409828502317162424903537540439218727829119536097244978055180557855541811825458898506925908589895284843235055271231973388683722622200753423813825309445017273896598065321731566067323342690247667163237010639152101140842712502756043232932861720799693322422456585717758880214681762140247760396267043130416274020097499698895619749607511962697171023359383684634186691436660050327012852969269886908464878290190317796136450103076963431167466805783921745918884444535374831374337923761153960080075912571571683465696778530623752308596187814765348421925400659444227668010775119123923994886620053965)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [25962682755250377431154673724076193,1897361958441785164376556026757115428456469603034988439598885702017741960927686818,46773449806549502104435078530350984275945426694308,15543189163555104066571101064289390245224063345626579526411983338053829177749424484551,127329805990990925292335436010882512443125357716555838598324879515659876624192777478910272,1897361963853253069147531209457305211474529184353695361847986445232267181998125383,11330118039870736900258375333520554983353332205,252563705030938630862013134181615645169,421298986461989858204625372194633619253787808205368782406468678130,3451289535868071919957456091603157693707504688735286740095954186056179,277154422952923298767151708064971567606,24502240263407897550874485151183351,51428098933348371362869308128984317993125216760110530601136632,2832502324618123503888059150843,3451289535869150808791577975008240969917257649498957541702971851452924,28272963877831245168291480302413067826851959975559926402518414705090802174,29856974723800339718409379554701823]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2659385426127490322774532355796369934060112912630705767239470172155626838519628334027874758997373189291463795966166624054506525094973601732160396868798324404492590695526150847365020180906489581436304712006483601760321369487382757577194169654860100576325894415606188235498384312890542967652563851749221272010396363263928154023858607542373390407107741100297708018462947441054284010063402486522111710516857373264824121484588972195144129007410486307667053949480178877628371302313472865214139865784442244266258917673402543536458541533869707247910253278637414859118772427355586857182603820027881734019297207185667059980829311250355374042446700221083131969183371341848432566083089361898127719222973409179104962303959483900138841883607659655304073676301043038604984863203459103220492250816154905791368357886632609076797001954634837296311343397028742810412888492748794991278927070619792195057953713292761348580701584900737990285769413376445030084704792277993665393791099624239901673683415503965651254188693404922505337046885535352522673054799539994058981868510743622920407671736099047578048927353344215952515731930259810812448766460693304763473823489809673907175981926474535641815752174025254262763990981124369722766603943557315205887949975804984358615966191126627112568770290674341040891848866679400128662302459293751106927880651647581763496176202329980739674070000440371198257249360182252088955319504890982268444236419022754631005541408831276155525146954707243587983312507614930283108581566864480643318910595903098019292441885432644213997074585788615857406124593546641475114937320789226273620781041696042673825104764030222530032940796644564828256067432313972659235641942475889814538736840898664598554721834237503607760334858620062929878111220109530592827747640894422800468399270371355540565461619423250240743885106916089894352380859257219756307507725383740989144851893217259997398354080912789099046847083846605363062254677268599989857372898602304880591042481057321858850683700347691118520564849600817139719357664823172901872312035106469425902002297643158621974082463165889899981163525577151643415629825119123536104508203377921671534700632797650234629045152504901623890199748041530801709611284028965833286144712969209221393420000129659468619200430859870635405146815300286652535735418060456323714335137547455921041868099070381589264058856266175033165306294222199555134976075660348464690678614660877009217955717072824813614074154382826517668442556596314011225786674894941524547529750056292916436536130183596302365982141245553188976018884351681930666655910945475730959250213674153710177654599898518348674771544223461240040884851300927023903331340284869834485197905817853206184769128261952366288707814838948464766756635879389940439500460036262039445551081923643278681735083736340184520467947435039726307127043101158901924812548700791875145149045466391476205156057852)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [473911613621687650901111550,3451281304528807458812143412345090919414494585763860178911809648898815,3451281297096620918412291049072889769404621339752646257366785869132544,3451281297096620918412291049051105716152113260319456509428030566740737,30107896884559181427458,231611567192600728073285535943207736538305303822100458161636856437376908440323,290170534095339431124185860,275659882268902548737274629,28272896466446045390443551339790680336746195318840610304051277083179922182,3451281297096620918412291049051110368693685493175117378684092423254791,28272896385815518563633488274005112995615200260929542392699606691195302664,28272896466446045390443551339790680345386420759585969812235447935561544457,28272896466455084833799256034831982281381664434157058633583463474693845770,28272896466455085569397115650458634293388237466305466770578242122822890251,3451289535868390691003308494134495229791791096143882647098368784773900,3451289535869273408434847246116909637679429674233647040832746539627277,28272896407207881326880133822211675427811800633739623527432859229277303566,28272896385815518563633488273425228274274686134353760507665578031083074319,3451289535869126288862924120786507236364823244552019641877016913818384,28272896385815518563633488274005112990962658688696686731830350629338788625,15543189163555104066571101064289390235722473785944525036547969823786846526910104744722,369115557340331188431196148203466131510543767943279477987281735372076330431251,359164674671499327886983016679282014429403378636075992015140849246396295852821,366401680248831590100956203242325008670232752677678527267606948246890866455318,43401632309916161716308157153046938148066906610113915437175151353166705431,42959920543721565633912332777861208519110035635895010697644749802843550488,44285055842305353881099805903418397405980648558551724916235954453813015321,45168479374694546045891454653789856663894390506989534395296757554459325210,35421856179289668891419,15543189163555104066571101064289390237184153829239674655728356773995118347578645820188,24793595078733511176989,15543189163555104066571101064289390237184153829232363658332910303530480872408545145630,15543189163555104066571101064289390237184689112465301034306827587217255239126979883807,28272896385815518563633488273826658026715434550469305704738465368417153824,28272896446699990702589078833931039261674789242407560977933630577954435873,1897361958441785164376355110386888457535115880233975432003360323205740345892451106,3451289535868071919957456091603166333933272250265166264659379936473892,3451281307541816291797750178986272501010166035324736599868666775778085,28272963877831245168291480667877816259968209383520442312526512550358987558,1897361963853428381210500446338273759308812020535826546520651805711532843414237992,15543189163555104066571101064289390237184153867352629871324986346602902996695432999721,231611567839646030504938252678231210557230252061763418038877451514577331073834,231611567785726137170636973088897358789152578878552596991535749929656206144299,231612009659252011769623207681274456634937729841968700430440736778580476736300,1897361962858956749507262025674342137660528674182252887590087132393504894568280877,5351970712415863989099607120145589328249972849650002463014135458313006,1633520203991203478238590009981674600706863,127329805627843412513350459918658684840979194421232839619480312302057365904124468586787632,1897361958441785164376355110386888456687453435127792055469970284122357144234668849,15543189163555104066571101064289390231337612051134951509092743284598979924878673720114,21251820216580740264755,421298987369239191749529225139780876177276992795866079615221936948,51428098933348371362869308128984318010050621010622907922953013,231611567704880853568406869999147224641422111242781156360149936778330350990134,3451281304529322389287226648650292342148480241049825567572558558966583,696969406425897053925368457537443566367549,19797454239743702809986264134234943,46773449806566117454382389978762281857601324233538,24339485793635942417332294083851076,10080411174667400770796682256751079586336827546189642191287436561104984191918982505264172602602321,295009336624980509334483812,3451291181373904289426850963751293395687237945555244146290419206894567,25962752094399687247816815367074792,127330170322956611566314928414828187279278394780315445296459512317753614325999885106459647]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 110376451619953951949958718993701738736962104279163623063439265750035936185062536397845492063371322989501495007676820796649555158323107984605871286632291797560234729335308189262897055118074546055319808674224781516716369968749583852354386701702051365122272126562355092702406742763356834043698432302955470400416409048794385475811977615798366550188413365315566648688354180687679191898706129240693692313063277435943068604816087508574875508195736891320083283306267115159665819582155871810620801744508308423405465335975523972895587920095528938628998256755510689989095181493813813988818461168785859019184183886190211829819167255986723225572549465567156897348188302807311510407811074016081393508239013975279195041064510928429825910286694993450820963969325026044362994924690819218014804969561357067513893868036319184674099728940488869394858375533732228315255615790414138598991472873038805421510155136605410244345092816759029694431255937772955695093591087418821979468193474578905092013731645948373774484247647234887570204907721545202532794869626500354641586639747684782576856786477890826815465962104678133969233707954178073142165621394313158575402635940462810727155205870937779240485048055971643678719907315651771707626326123217682496415489403951875619251294223764459921012778540196177147506545313525271060773376752025571564176266545971911260774824637001776583423159145646858667135372841728544574580839558832911454662509372198039223254727931609706648540493482919953465476754002390521061437999092575983147521288137963682123113433401115931547865618723878486005312004315271335693204197227804787031711669962736736691794607572158200888886887993642395621475584729011508108484835471775850623315773674814211056042683183457833033107827025177771439462884242726585808486066621413332480970305371352712074729622821479191682615869813192916163484139824752576824360859765293613901714289488123377690410995571449088668292767859246654878360031375211678002526481768309535591390209796417759207597073702031469977718229702253364428500387304008567442855361513914996002600252939241140870903854646368742132064305919707434745702618246835035146496289365677561240242331958847890497949655147048609354850117665912013896523505537404012294304517662107222863562120254978091487951837045526261069781003276553609540622258226161338072920853210472982951727408974060192742272438154207630864254597902953233347387441636931290130690787659337275553815694033765207032459129283798901030572780930237174118880987557325622841232495138338411997895488189649334440857468115071853637259669125024052622869473295423814732838417321421891338362279822755844238040588736027293393605418126763955036226262011397149766656053526605199466891429848313407571249287637009015268006093838994318367443546606641778301992673799068797780060262731274449038930862828595478835288891812585238764957654306457049010773332285856373699750981468459652808118955225477625956602955015736393035848368224922009692529271499695583382103667464139930458949718351906007956190679146424791650843021549375591593548309628688246381732456916461238766762242601507537916306490849659445250536442314307898173581970716910228608341603794193598121412)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421300193038651030415466094552287628302996621185980509798169228293,15543189163555104066571101064289390239377075438276366289139368219352375122646497408008,1897361958441785164376355110386888456509091034335054354337646568720782565641958409,45058051433145897025292498559993424256658174797756353564754946766224143370,43843344076110757798703981528232667777026779618654365531046342502835467275,45058051433145897025292498559993424256658499355928928951892357235715519502,43732916134562108778105025434436235369787886433272214733301152584746054671,44285055842305353881099805903418397405983975151045845657714154522649998352,42959920543721565633912332777861208519113362228389131439122949871680533522,43401632309916161716308157153046938148070233202608036178653351422003688467,358260048974332795110236368358901640149304360395924332314085858929302045635604,1897361958441785164376355110386888456687518776653238271101425716684459211416024085,1897361958441785164376355110386888456687518769342240875654955252046984041315349526,1897361958441785164376355110386888456687584120173986922852530299538970516208399383,231611567192600728073285535935899469913954575223745204710666781386193805161496,15543189163555104066571101064289390235723098250368885883844426777843803034988975371290,231611567192600728073285535935899469924843609342592753061197906912793234060316,1897361958441785164376355110386888456687518782635656707870295981676400681144726557,15543189163555104066571101064289390235722473753272765270734000693912328034103489115166,15543189163555104066571101064289390244857974121866114743793821228512639992484684805152,8544958609025378183654334199018716746023433236074149298013193742112466972094343751965347519837218,15543189163555104066571101064289390239377343068998149367552913225500525585679625663523,231611567192600728073285535935899469810471515429856822259898867496920285623332,127329805627843412513350459919261360290087859139342734690158192885180015329443132455433255,1897361958441785164376355110386888455973818699739070644909996471572301343629653032,1279385922943685105589097242781008143825202040704756912115182667110261643245302716454136525865,127329805627843412513350459918658684888875526927372939480366967505336968912391045360038955,159656302076705067235944272756193779062491648468967533593039694078627416081010108924572717,2525685431496448285460685861935,25680894312502955258929,252573928623278292400632431446867751987,229722915021074664740664372,24015403058946036005554925627192373,2047307549851606683909311738344244720186422,25475320552990240487950333286200375,10142403264402074500473618697729121,84415795537810231953065727845861864546,15543189163555104066571101064289390245224063323831892693524609018617853140465267684479,1307904426612367910796855482418739438079931584260279990885633453852747106944813866153365386385,696970071039894946382862043457019874260217,3109834742898240070094595470587,127329805627843412513350459918658684885876523827845019831158375526313425037557809190941949,85080409288071160260159539982821143813,1260270776550695651383026513171837527790980440513623318,3451281301114064114761789076818415491419866928919849845265979168175457,162184639830034396645680959728705975651,28272896418726413228128576117296525043251665523153823715295808411455632806,102809329023410585823691259008727222888345589605778650166448265173737522486673445313432265650886063527,3451281301114064114761789076818416820891538831168657002384183060772330,2535609512109944928430023751147,36602375751213430912492,2535601039888029507292669982190,315253330116478759765678395596936570617646769820408048520638301975917084055774956346564397241104263260098880963786239]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 131370237523941292369653661536346777613823542816370303053580407182495836510005554425188083267758231695317533105913602170167439049784438256182720735090817283470860564350474510652329915459713279005019587595648106748590874534216466213592017960962547631175010749635995821866664072554160649875126369150825699964959567617668412082466842504292464845023477770729620510451365469671589854546986225547611090607262567506397475199383130071123750039212373835175369143557807203631102719234282123594347031053630608140106355335141757992815520329650923520158044618770363031322931086075578398626761783191552128052622104240496723937155433368583646285094499101715649634035883950510753322110804208695339301085811893903772507619041573294723370780780027107537347437774375042113682136982791969479343125688125551762195763593942976928340055906106873006123072726027957364382035063940602594661770398359948219643134886391477526698338730712256743913607468641690140687617193253911640886705460595717737814119825899194320872073708958769825500409354277448312059239498005986033948037848883011788389323825529073592928274722275594433414249883224137756694595739336320699787348637773704150933905676490617750557677788004745330597666791046241053293530243123814961072537881821010142552482463177480593817735971229153216727918685967870842779251091005343440648798843488749477457823794877130536761763707164578880359806364148223979302930986700006043122722307412545370586425645823717586104750094359498273904747939373553185868497506327413869366322659742477289662225604771779486788461873939277028746826841109733816097516708475034452367075559664564773070850963521371065160984574121352664345576047043705454691021574036832513824662493337708974816552374177971977256930419506135487508810328106296933105081941453520365364403567580043289220887616386209858976453800619837188413886637998520810441566894602540999993641478431809882836558232850846389620642257235108285496531290946986661467473604129981721352337667513328555935183749042686502339630579877563634755514903013569155514553201566689528017625923473532424083542579445616869773991616916701570932194394027234331707187734728539251301079899454062660703262042447070008492433278891970086435457522889728806440516602963069780936446000364427523737317714848988488720618518929305299580531083938377386020925953190013065765668959550304733504155763304612112559344396975951685196013412623980913704893607217777783103595837856973614872291132530457237050031245752803043776903274873453768270005449634044138157669025544042760495520599484995242148827973963967017893441540853453142927823184107354145887406173286159819243528554493155003276882975885151681757695320803620475642004224729553295552550918621190914406041631751403003132922102682820972398157695034572325479449986689808802051594410465828193659636473254222077243696217861561315170250538116639791431306149922173111294430205377410816455883112743407635526469025167622851782441237985410456301016218515564890887901391601879128730128541118395764210153237562153437156847389823915017637117)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451281297096620918412291049018438608927663626281707367731099377514003,23042055367062242984571076682069524,309522350427393520863950364,15543189163555104066571101064289390243761624919087712907238775291723558798209758180894,2535592586705766480248910165535,4576211408288331297,2535592584787070889605378651683,33059411797997385594404,1897361962858956749507262025674342137972766329551035167806420486782670106792998438,2129510768263911259776335066663,291380788044465580995556904,80936821775580466579966236737551009234813292376290922068724316326502635291577481608834836849685870124,3783299521305050683868794795565,231611567758808974425494755618326564912945698231071194501432769242453150447150,297431321127621364546647600,85080734083975371739830841334800856625,28272896448349914633789101704814029463567565864939110448492136830944065074,28272896448349914633789101704814029463567565864922185487017532022498178611,28272896448349914633789101704814029463568133802125827193030821726607291956,28272896448349914633789101704814029463567565864934274745213678314245240374,28272896448349914633789101704814029463567565864943946151770595347642889783,231611567704882500680000321165836529365546829037025314075626232066716390569528,28272896448349914633789101704814029463567565864906469451362541843226998329,34683500108955326232122,34683752310534458979899,34093276356190658508348,30256281531265033844285,34093528557769791256126,32322316867520503625279,28272896466453880218744349484626647419419208480870717875637290819470145088,33797732176031713474113,31879811257309774591554,37783489987423336543811,302267762221753456221337156,280504588657459513487668805,3109780340793401336040654812742,2337507670063300966395765470791,28272977366043351469661186153680391344447405445831926945344772560454071880,1897361958441785164376355110395869020969979370753595637464109233220593379416389197,1897361958441785164376355110386888457624340663024630073747281883189306806877730382,127329805627843412513350459918658684879890579611969367678996795966593810868064544197883472,85079273245348761317871070309357368913,127329805627843412513350459918658684885881640689496134264520323665993200816506683291252307,15543189163555104066571101064289390245223438794055373144023042081475390920173934261846,104449767066997844766970635679065438912360466727991411783394093844277945566225491958853697007703209561,127329805991006303929187267067886289154216000177106555673917963386088072682042443707627104,1257898212318371853040361059937,696981374102753593381905757600422527678050,15543189163555104066571101064730775910719549905035505359608378247080269781141906437734,1897361961313275613795267982482341718768927397218534892363485132457447282625656429,1897361962748879293847705976228462939046625302119765638824152696111861463587403375,421298986461989858204625372194633619253787808205404817803778635380,2069125489979346225618652635206971617621621,6899668132963557464010732472324232464103068147028426604252879468104856041906687603243902944427084121321158319,231611567623966457167733134320894956072937563511370406655699658035909859653323,109625290238385477457649492281969434623558860060367,15543189163555104066571101064289390244858598711518372841481122876934395400687119677184,231611567192600728073285535938091990147694638558817949699445525934650654504741,15543189201552696482405908302951918819495773914030536611062424792894699353435808905000,231611567853126003838513572575564584312604424237286134247294524125290546771899,15543189201553138328971836234787513617206035160428073854125956636128942645870238545852,127329805909460629709504502973613169568257899913751918092010223852455837145059024784242642,15543189190694316720298162545941375324623992469971235155951531441221999137992727246819,15543189197931322297630424759914561887666986710797949605697966502033739557750214408189,127330231001700432973230768522176817186673123916814870748564327681611692397568587182553087]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5355541422259131408052387932617345477134897709245845709918346769222029625744785761534937287676770409561976459811198097103633082810636741857716860575946655734661323646799271490906437376219436220119060951920482061402801973655809585377184590827352593243685608149545542513240738141850168535509781498106832260263317485527035762079731604074841390916024218028922095966825509063928896754614035857202387470448614709222578425086532977815637834670360348417453171106676416860829759507431472078463957768113291022808042517745654570552095577830588068976440419691793331564929024833917808791412594429316615136324045470436742196404699762715509273734097329078135113648046363607369245938505700788590783343526930336644452042105851602121215311963600747077044712506554415832094785048942180551290108230397810388806102823224068672199180006742407049644169438606487337512876349588225869195696420957983335479427381790866071823478127083408203263479856648978037617033863364182966364075775518767216820073104583990759242760295949160550360341194642329054704784777528667707690442713716030491989517220411387870702474746664270202355641466406743657025965095217204309559314878639748214305018037558972325866221181275604986353831017795056892694515811380276809753205529484952348472663212786320097815380757076342922808231633618887858341491710011685439814258434850085088206255291923905807829430325781250661198240538548558429109170145277211660537451182239978818731168102375479852982373308125882803217114834597057237593168900522959814474577511320140853691617568757318769809894636632584702035273375991598850555750317039672699026455530081264814904366761536451615265182712850236961084501830712482418268091067324465322537802232478883052020975505877698316364632470944188334594618042670170234661643390873246751700130945133032557331161112793171529365241395933890272055101785678502011366623955537832779234340876671317259525664706147901933992394758659779159919709161724449224596210506132305439775478605102254092976870611873919889831977364097274311325084426263280851541872702830063382421597913074269710072685103426712239515894691267980408255826206265228165832341149256362744446998481391278828022601791755219558028449806042071210259045198211973068846757736637486477470859609587946664383411148593857273600102008534581442580084038522605116981311852367849731033650447906146807238630160576114539298945322666087470031277138461471795567861765284009879111601704448494538648659230774508312650980267025780628968268338831611953110086652423994832065434089899387971901589676463398458971496969451496872846804301927938404328109823587068778249705360118361846914253663708529410619159851564966722662339667562843416474299601862633285082396392836475051081820932363836785917551982582770695995530930022091648666579082423337397828105511520199318055533379195621831238229765101293128398843901120465314324694331889929208825011180960625977139481458885920861655587412988876810214197189372382943842098855151191755698272085063927978544774620026433453199787079999457095189218072447672919100545170673878507672329324508384723056)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [84415146025286791169137350492324018253,10142323978210678118726260724512883,30505942512520507894598563736074364,231611567853193474748059520404539038957064359752635755800265891554586505689253,1897361963853104789440861880938434543203820904178152618008353646689708062081464486,10304424798714862953442647351408809,1531978384009161380286384508143771035795593106832782143477873994975711122884027776344641157310,680645160330626596670577655255639759173838,28272896385815518563633488273960495167011985366194131611673533490515589378,84415795290178702323707636452680972547,15543189163555104066571101064289390244858598711497769564137733187087053587711448234244,3451281297096620918412291049034772162540037040835772897907614755502484,3801447146244127126,10304702164991035156711926851221911,3783299521305122719464814524825,31731660751601301830044,16771870052986848982499217930693102550410672541,74375069601231430806848730056198145138749967066224935379031964798548780874262246731757219056531552674,28272896385815518563633488274005112990962658817523449290199986938401700259,3451281301314931370294162905873556802413567090285446567704032684456359,1897361963301167320794751710065595927960597535650296668085675900832192516179540395,280504588423245939216595373,3451281304730214188694958704200931331001900129985348887757303426496944,231611567934045337757293635235469114215343684450013023992348498472596709226934,231611567934051922989619699908855270820398706809925857743758359902583757126080,164844312885051707991718555594561567173,231611567192600728073285535936995730098851168548155885420651540573752174098889,37192960009647294953931,1897361958441785164376355110395869020969984815270411637662533188919035036949199310,309520579377813059704207824,82030447137971972542152487851109819917486462201211037688554455510395521598623848276078167326334728658,9479485557666741783863218188095041160495571452050819722556247447932325202565694367195903478544853,3451281304528807458812143412345090919414494683687294343604337648777687,15543189163555104066571101064362959019785981726001435619366516751295844002725995919835,30587072144882958287814647017290207,1897361958441785164376355110395869020969946698993424244631175597773557703417706976,23041728526713354999686539709659624,231611567934060148101778548219343646708978380842524081052615920326355975059960,421298986461989858204625372194633619253787808205404817803778636281,231611567934060146293875162725957247779186747166275427438192889385879574854140,916137630932386842731899645449228808647994912718250653129419015059033630606379076029079902849400794397183]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1122662296286592842330099711610530990998969779471732684123872314441881816342271662230692405765167220953942525781622507053121146211521487356314023736371608628145980311482283460448704252606448425482893509734084142168203338901830230007970521345893666607011033530144431800256288092161655975632616556558885209865153168377890433099133343172661918881041477090419882973057509060447103658613853455131552198221260417200277241106226554625906091112118147051965631437258057695546261099746033823511726135209472094324152763224428547220992886152599192289927176795498449176955710192399584914044808117209408206753928644302421071808583035219240530883708311021409712971661886063402779486827106164204408293386904553158108328533147563629129595920370483792809632841922330682318371147594268927187145690303122792530301622987377985690475433639035917768353120102217052331890354171206261484217187478178457764876049612650664582937599726522394919211699153779488779446676181606201443882015213119749785587611379629051947312240630676468942352960745580945942267564786518641278333455180950680138371810959777210171416126682725241473430514800568919280686664881928002233346214298901102530463390729175169204168924979765911955498998084764277547485974513130591187705622875327833376057028881587670154418589867161830727177401159768632092736103686861163367622879630772692601493157698000002571491262356252879202293402987109440583209785276971461882609633613109734108945307716434362298491494418515641512319378184716085895702046257360106706266151765534913795485264840308700340913536663840631796488305255173613901600002424323494761856440333373554127607965024963931345121312205208410692073921392678566343067204164594553684079661133118074622929399212535551678182101811986775951315808131376093135232098188967695362790526482028370521675789042722365202873195145817008188266145564777463127681546169643637320357986603600078886072036889018922897104463310550677760867648292479176509768785491297232239839420013464894444582103095233279494867514214374703275596952046237198132222631065949216673467466502291015570010583894374476400631704106523456983205529532468800028418301589055571548782933468089183054068480785746849307946248984516824417018014769939954083385335613411241486498979169255011849854789529638926614753444563068944785355127901799091748359652792814281331016087675193382270244086087622458338444071677493933021760738049546631371223951875807172999687781707349217961861363957178452299607228610121005306018280026973709008407605500093428557220915673507582650006713416414393139048406248524998706775827540023159763464548789367119048485122500210115824656586193895179376786368470367818660468729562729992469531945459175983269111383566319965026364568607294294836220289046711257920610020402267918455560026341653439553148430762173888888313904916086357815184663031106888942167215868849410091514943467432586183390254565045129091531209433263193573360140521647344970803690236249817072456521570020428482910361038416110005277828923205808722541076818235283676)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3451281297096620918412291049072889769404621437676080422059313869011486,421298987810621854223322102506978578336724710988109082744924846629,421298986976920333287861677400045091941914178534082031123088456230,28272896466446045390443551339790669456350922708287329662044219015796013655,4206713383446499256509075484909989494083939214750451689215918798121300723925245005834357537697285497089312679208052931169,12750704599036941215675572193207657955673363612135801545586052887617685536115526691189299524582021,28272963877841088865384854916702803134050069521988755526023779469671447256,24339961197672090489566136931367643,421298987810597907518905216346985063415298228355859155700916599711,305893801810869579735677856,1897366487975900487545561118169453840423539302200930217868876397233916494914436002,127329805627843412513350459919261360290087859139342734690158192885180015329443132186999716,23041778044314926414897535674629029,3451281305533781302511690671873604017306805200645992480973918986746790,3451281297096620918412291049051105716152242006083542188976620075662273,28272963877838476487576347780991968063469833848719776198778210830305377223,28272963877841691565252118740945794129004275221346309737115539285671328715,231612120087279134690461865186039260783102415426073636078706003546643962444754,3451281307541816291797750178986272501010166133248170764561194775657430,127330109584892856300580754185238791673955572508520873023384825897544769829449720000330728,842236989759636668415026878120309692113353521511828870951571829561244793950863468905271178849395206437886,25475914833118312126546698967104511]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 12939675643524294085008212089192573170284577777927107378059636635395193127472890082186287825297887653628753392823719398976893332444957726005089685140757815042761946207202986282063032133242407750100348868326611867709317568369767025828264208355170294794080178986056863580424313033677866532563895332901026936189943814565144831821886604389903975238305103265768226187268584770865147523008501854275092439489381412775696835045058602894250666002288133142176371428523950465042391463317827477379230874769588738745092955209504634835907643322478227071826459501607888857659835476302280942931209570170119748842720581656037705683756537438753030885554588874157655705588211684663867969123871448285966059508445074539820672956841760810708312976669577001127425592112655260520557939549129598524687018066514561631445363445078148903240760444172869575736306335271351179607878026091229941361272703294594010136472637006796962618039495119091090323092456578206151986446708272724408635287933526463686123567108550652024965483382167544546669995074072457162245226768873418762481442494543882727587947808774501727337724956824097184746358927799277980366596059548773523116328962377664344371687090773749205652599019900571070198760791796907901699767859176079431426705644678696125259524220086382572336426609147863739939710664925849416604461337956798953385191433238375756048055607028689131679764051370831878373298989230512768707158426442596971489104850509682455384729939874611833687243835083498894171927836041043163014348084908871807411898830909937019990566298608680733006257249455432580270036393752100209418106183025104528468059202149311515249136498583915580469014136698746951787710580155687165294632073189559495565174070085990406731489475206053813393581845137214734597026288236342746344056957252635067381806325403883573316728648869187049706753508816150216400400652586988318549848958599243592383231601573563399030688005276425341475439333508515093667601668634434505169943333982029118449740959849295228168489151694876255694556768545725278221627533807969005905629695482407976232740514122625641875508184465602128090142486122312920514907872848410207178103965401302596470262686776579816497019209618220978407930981891748299951789664946160833561700535531108455675587168215645220018548155600397980448333473753921730746871912578090593544966748883549596229204573043340512038281266443189374728016997260629823377430556773620727029907265187714987787251900054373214135098278837138656695587567311616389483387389828094436904374299629200851302770348830652350130947207044868621897810938186947047318835757232609582795486655213716484744961120586945688637332740272698869254344336892582914897526362122160183029491331537266575531775237561491080949484219012301343955205921594100952069077754017570887196388931573986777183978676252358532589186405763535192468277319902568660390256729478658228817537060250525541510994525594918640444)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451289535868954649362347141234371101497782452236300805514918313770032,1897361958441785164376355110386888456687535119513069069124563366052337157766036529,43204940484966876809023267388385049653,25962742176372263129405669858786358,28272896466455085152558328534936864819917846081421368826281200888883100729,1043085767703293235309366967653651946609668316589039120223166197803720449330199359397833915450,851205811356589010597651757875017552909113634538772604907144849114974983047246722137348322769232347446332,15543189163555104066571101064362959019786070988879901849900936592301119807458905078876,28272963877840285200203296190731258283135479465447918921328280433752718429,15543189163555104066571101064362959019786115617595548667925188523113802011780058102878,5709682305021128614982271691762444252172270687,1279385922943685105589097242781008143825190071737633186792427290048659308827865727868136995939,3451289535868709450075808599017033765973438360454075344835782974028902,3109815400085126236027799714919,28272963877841691172834484691030017999861649267273411730065804319643319400,1279385922943685105589097242781008143825202040704890716586373850849110857554938606623172410473,3644650234838872595242509941867,231611567570086060964636086525444961624506842722224033738789665042678133210220,10714353062808517925247840111974313476750799538261675588641777308511704845626097509108573891640442,12549966921803050027306061890713772325237498731174151185593495167039430503578475555732829917592700,231611567853126003838513572575565208787920478957525653920648309757452435242109,1897361963852808223445103211064946982140658000021718367210118852570225239854595198,231611567893646554366066342330996669387679771997801536406875333922447126609028,28272896466446045390443551339790674900868550024674522461504494701143571590,15543189207882204966462285505044045678427333392500730947679974766686011207958370630792,28272896471382559062407169466255587893059364730373684940385962734465760397,1897361964184752573366815476372530828984566123912245023202032264815866807464148111,15543226267688883755287007234803642530618477215585313437916239663084194963942955465887,10013482316646969304461973614637429189146296655421268758458390806826259016549196874043539772226721,1272149491666300455630629935343632341795548090330332326,1279407805652169361724334573566634595681742532925287574207979803313309145556393008887503961258,272037975092747905303887022,15543189163555104066571101064289390229875530518201648433582433271851922126154183621808,28272896385815518563633488273559049084335258167280946425207184291733093649,127329927459700497818699738358734903348669901086030681491491769843777905033553638385958170,1206052627795917805769470847743123889648141376586109398382239098611814778854743045032800861470,1897366487754909793194989645986516604727665498640542070772952542108638340581342495,307104349664727064778849569,15543233678382263538374175094409217744238047703069226429446263811490681231974048120098,304684727138066730312482084,127329805939126023067867015771286610296681963062519372293490796746326158444813746487344422,231612120087274197574703122317287981529267298301168026856926724556377612533034,421298987737038121557342551145785217408467533608976635726155136299,28272896448352124590504595811327106943379420739984858638707033086555503916,28272896448352124590495616345267345875849977300372649795834267037011459373,2535592586705838546647901322542,28272896466454281585456484424382206903938520477616656717798172459583585583,37193104151229019241777,28272977357810806192509201021105159586915018741438521158010314778940980530,28272896466455085422355367228108756456157341837707711510462018631286832436,17525953113524102995263365086461237,297423793991242603572084022,1897361960871361648001070053847959959370130571300421785698923852813838033213111607,276871169560024181847539000,28272896448352124590501602655973853254202939593447455691082777736707489081,15543189210599174377347618018106914598351492147357615243545203156174214565342244420926,43401632309918773088715780034583655243673194388402991478910586544261610815,421298986461989858204625372207925899211717965407096940728826117441,1897366488086328417574674489795424539021128233124155391059397883031795091811253574,10714353062808517925247840111974313476750799538261675588641777307619249108877260782468257098415433,159656302076705067235944272756193779062484705176660353832004786385474681441986232533826902,28272896420371917785449782159451548678298477355182704422653623198091754861,5274040586543808204226472801385838,421298987638958406941925664210849952955788229069061960255595789778,10013482316646969304461973614637429189146247567668360142225238355809332714920872438586075111144916,231611567192600728073285535943207468885804777506568296711553581026330500578774,15543189210600278872483821084347223750885526312195812675898206695849328140010510007768,459410703171459715525688796,28272896453289441118414302854914155529934660712903590745436397922281242077,421298987369239191749529230585630003178854636107557121838724070881,30992789678531565930439887118351843,1897361964405446729695005278226762857778320873560583869967805213269251782142246380,2535592585820304750312342207981,1897366487754855866719235478990752969925616173560105927138175132463256911456681455,11240523031188014341991831769338857868953042417,3763492480381408793662777605619,28272963877841691565216200876706749858886501462897474365624475087495151095,3451289536472046850451871408898198256857332793093139005440318633852408,35049261689694742664409618054462971,2416744297419774144188091252220,3451281301314931370294162861261164740890175804895856459172049081777661,1897361963853347428960866236699580432666683882150306291584612282599488119156686335]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 361108936951071799921977826496447125071138266511835948437420662428855561874299907943539938492075188876445553134887410703503356524956572888628779966492654091522146628844222389720168788209451803022672535068651408060357687350365842769355437530798643979935349387985743350419751648498005660673377518179475150510372188973597772338334546305143972965075654367270080756170292381564944657535564101159638137584804693378893208109576156388927509962347949656914936610661401025277837125796759046961002896826324660931698471437394363805299720888511413428895228748095017627189268814538214030486284171185699300867674205060912800612216806255952828989280230607911333192553739158664051214567367758700235203222116931445338214173411026294051848354791412810183053346342778769843015986867985917261393669889970328544863764112925294425420971108896839577809114785340219697510059237499159515730939994071505509132912304069589585275390134598567282457055231173919841379443502900906562320865540300304920281558436473058915458227202031645882916370122740301612086912226301494142059482873108969555867819678588363932951030632543815607496458999032986924125292940702596189189827765920610674889684029941601534335258778332960253475259506237757255835410176125305122764408536503133055469025636925168885594816703449598585545992727387772936541551252374785452222035573529619523276978714166175508461309562536328876541411916802360166324629067222541925513120381052292620426765459752531037996912238750178827161158760416469048874337551381652748508514516204779406292148581189285799952112744573006132061930977056929482254629995815913724974893397619115924838279485647111412776348722898865252185816931054029214125872715079019778605021874821342788826027032854870214799424868732526779173534723894390768698034187369537847494063061813745908279843197485888104693205639860916377859323655697870497662821801006841602795219072669015925603307890752510682375992313021573715156089140309759502135902300165810711768578297680086685491119345701960480356397560412437225326014029557006857173539886821000934063023346139481247595817677677198472947371407618331278015387352233135619501972612024457441325454646082333281288636640874034129366527143084317429314339047312041774748155200970313059140720103322273481033426350150982143499222086884925822675048601453791541277811630472041038888420185399967751803270786720159644803983508877978290616943935552489333713132556517508829307846550854259463191746082675808489356620665071598047899826990112630236273200609784584325658060489423574097351912688504994333136149927927679513745713294418977230865762602888446342119471986086523615067982622569245953440114107994790416158387002377405998977152174347310875738262086836529780207010051610859302534525629470265532888717912542271374447969732824911672993566127737992570739589095343438416304510517099007507644590476106791152215894217363129013847365505187843615460300325741979578164324425327961588180000079372089046365877933990331035595254401835715782953265449783331603050301790171221297686720036121565420895047034484311559171577570609459176085558794134986858121630345040275309841390083953624103691872335465639762356504473649119053792389748638284)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1897366487975900500712812139475419319205686595554206244384132955232153054642880000,23319278725499609595397,28272896423662926900092194243761438034112197518113730079264570471888109063,1393966072005861603024132571674604741934600,3451281297096620918412291049105559535328441734267553823503252995358217,1897361962417689863571493163487170243032010327638017195995125886605585406520901135,1897361964184536939872627704770791545207223756579750761294054454386811561680223772,1307904426612367910796855482418739438079931584260458445869150426794300279200732224335905734219,28272896385815518563633488273514447593938034067448170815963776432707911308,231611567300447097563709016687509175097803423692318793582294734438231775821455,28272896464800540833122345297635607708349300650494575286876193974677061284,3451281297096620918412291049034772162540066768321677221639020780371621,8544958609025378183654334199045681634828931349173753555480943226591866259721157612208674636218025,1897361963853347428960866236699580432666683882150306261874051339750361521577705132,2387028893541549979299991535325,2535609512109836820040680783600,28272990837777912318931274969428165737515462420361941103948516744101805880,231611567853126003838513572575565208787919814343527657494648595088248421662522,28272896385815518563633488274317285312116992188342116375427057735080787923,28272896385815518563633488273826668917749318479228330573428793781949218777,231611567853126003838513572575564896550264445561128684751698777962882133835741,231611567313927070495500776682224282566767292893600175455996446810403685449727]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1883641619747083155843706409258245733129284734501997174742287948548126531071510951412396049149100780621035515991344245547735529758281600988060930768897117504616211831844103589732095111542319875286347982097234673512013937623387408608364661228421515727595567626372299027786597632372481156449819456410258678076432000647216201868333274967514939214700753033795733306331397994487462690615288581068348351551149207112426880437619553162159080598101822341325648980955891312735503105171936789893180563569129359451734769456067034040441129072060635484908687867244045809633896980136640299892527271616359793646742719926117342399036166607314480966620421294371480884979210145440577177331461980358951965640210244956701410125211401320808803786391764687345964747899711741241349589303970013757107060048159593626731917059846586091756431669455696608587270226279046532280340830612240854717656811596130166743108377764636341604133494272030073277586002860512961451997024813847834840462063517273204055415417187225043241088921801567563562824269560876136656269897842669059063386927383065424555946292157835429188687360834381448115812191719895767688500075878077711802196991812070825936111002823648713316910652756752320554184962008844691888827877891645951477594598605477635648375616551843078072434576883215871086800110028123930530962403406515975722099251477600440781348223017282042333807487819097747551676031651547676603497181286225505547613230036105867876582058466030933529171683461170198877852292415432076235125487865131917557428486772890571316141394253430442942428163490686110291818989104280369886764670069115863810878255659584089489089290167910836322521246867316422949343389601511034374854042450931690713272350460538434029040274489768763568258231705846588152649619051722623905738325103978576541613846988552918581274153252142374407872624458303675928715616130833540039315246026980003961668322900075564336130774907380773608350548049382921376583622982407247739220058164238171827496619081470023814007759055598781715740052149820475922574801039307655235455711729896509985990633629760540224535573243725098001702423104374221360627250562274428445709072206295247108452869242028399588986169285599668975787448011484667145087009069053679951829221562874249328038067323327399320875163289350259007498406637369118703216212000277935928320994426989035303192754233778277490907743601105335462939575292401255306211100949544534889904136818134261337304354670488874026287071558571732885629828192130551547545337019959850744992428177699401751248128423045746592236411157336010037262079432789552384776760967331268772677587529892088259072530211413225910658355580422731825293342514078833030234841458510488687069192082330642250327676535671320016522756714372388798873731339637103355650474790422528858372150952096565888110252501396939241343954913020469030688266178283827543280489665075162561524620841689161272871005738278916478533678685608474368279670)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3451281297096620918412291049012994091056888924249044289058075225014302,231612341010568680876162772917097011542285000860952999120596536542383127314471,231611567812751908037572706312253654700885439433788304596385352270146282897448,28272896385815518563633488274361875911483820805063902235496091153297489962,28272896385815518563633488274361946692210631391048993280223713863547142187,3451289535868071919957456091603157693707504688735286740095954186059824,28272896385815518563633488274361979367958081568759835600008385875105726514,28272896440121387314734007041985547155604778325790038804699131181022494772,1897366487754828913356594837860274395409636803354350403341054267645779698160418870,15543189205173187257132265188537435275552364664138776626603741438776515681790538465335,147223221166502019264967145619693072037606219611332926907762093760651995229406962645909560,1897361962086365610524077276979051890740134761462798830723794376808752425445802041,231611567637446430501308454218228775810544610173637491170347446458515146588219,1897366487754869318714170275300836779668008652666467439075114711327418936370053180,28272990846016683769932820134470755913746022791099524800933334365714169918,28272896449998432003771890770604217168807643690292866632880659376425058367,231611567637492507240334904447795705905839687226603516485573178168186659323968,231611567637490864748786416227360317577833394316318700240758040891978756833345,28272896385815518563633488274272743713410594687176620878436443677931782211,28272963877840284930406257497559366646895983709218396193445257827408855109,231612120087254451720367536030659367359882172308807460601817299624585090482246,37193103907133142908999,231612120087247867091329819903407077589194840025523576120118681802811812790344,28272896385815518563633488274317345201813570531060034057014858045121806409,15543226267688883647379754075832842937221871059064654410187074001477809317636501061706,1897361962527672924861314963877473856583469114479765503109291358657630732387532875,28272896453286428109581317248147514351011521033023861614823055185715052620,1897361962859482529352145385656850759657986225548038687917105055630521954162622542,1897361962858956749507262025674342137660485116043822094204927506113734684345024594,231611567192600728073285535943207691931370388889841861105986392240168201273428,231611567192600728073285535943938710391645329941069235750946858651700679327830,28272896453289441657864706592004682462432491141393991902917270505568256088,127329806013244722302054760051217382209112933646142151284041551522059522285029044922531929,231612120114245666590527047941784933796788667316862077498236025092463804727387,127329927459700498260451970808234875667332323180799673627859139329565552320988562425036897,33797822252425529311330,231611567785787026464203089607616690424877628863561604978678541873568203849830,4278474325141597772667568865383,231611567799206110504212292986230286496934402972576669768811337092387698557033,28272963877840284292876139145051952770823717775532170295005142448524410986,249915310332720821361346822058496770156,28272896451636504423598541675026361305233938788218568783427205015987470453,231611567893605416752206877952945815149360844206330939580832833699464744976510,231611567920611437546888945743424684704597346580096336147139663252426918379652,15543189163555104066571101064289390242665231087591006202009060311192803850247866335384,297422760919493896913404058,15543189163555104066571101064289390244858598711497769564137733187087035573312670318749,231611567637446430501308454218228775821435640406168017252781092299831770005662,231611567920586758995972324002290387912398666530114079772713457525078184870061,421298987369239191749529225139781930892393329540479246402090614958,15543189163555104066571101064289390245223795671338687192846624044181979843347157532889,3109849250450833332205639352538,1897365583128592480416753317324997060240785302205942166365853968741622505366536427,127330048876457407279710561693912071516098668232785506150430457152044813177896788479099152,1897365583128592480416753317324997060240785304200433286285854237557123088089268508,3451281297096620918412291049002103059201755784383044843668548298391875,85080734004695224972547167118406107464,3451292826877186562369540401541522808408593882369532271593274964099401,2931567749578026538715784069451,1279385922943685105589097242781008143825193060142570923049476035017885809865235667072850215246,127330170293312027359928478414725528435788658103089120498716346759153576188444266730537297,3451281304327940203279769627902339676102192153307068946665631634080082,85080895838117053451504975090853888342,1699015334068589239360397054593340045001795552892533881646373141141924315028387666010481541471,499305107032317927720141155,3109858921414632362676747092324,107458705337282107754103633880767787002163594589284482208174439430695767344685891425319200353577156966,33832327020620519869034866661998951,57422674033775516105783164675880173426434594315558334303444381573054666574056465077664066610583414376277371437416,26527453302981222304688157422368236123198169765977708480574031346927845098448008536569677940362210873673870232360007156810103,3451287890363514598751413936633976465828790450491999660140681287876985,10013482316646969304461973614637429189146713503187850339988931806661083516483204386699661802389883,207399332772073535555521782863250203758302178405539104648478598777513562635856242105008512,421298986461989858204625372196627461247566732226348029412413194625,231612120087254451922043961181962638768631000758659730734567052805521795891590,231611567637492510253343737433402472547015951666823682976623674471842105442695,3451289535868586850432539327908365098211266392539342143501144345723272,3723869935610359491758892269961,28272896418726413228128576117296459705710657455688849258920247670820749707,15543189197933641338326131335413925290339565305174285890673476908758961870804305756562,1897361962638599686313805089990227476589594425532334653763246454155410138502971795,1897368297006128825717511580188240530178889475332599432120521658782407104364724648,696982703330798934585419080196375429759402,696972068289363150149536958678749095805356,1897361962085961158666718856955730131529200766205300156374417541077827135696978351,1897361958441785164376355110386888457624340663024630073747281883189339796253098419,8544958609025378183654334199018716746425486542133280786375710021985206863447906892989936478110136,336095398351193232072327609,231612009659252011769623207681274055205171324085929844611155312716385121911228,28272990837777912318931274969428225627212040495686019225713792305106698719,231611567192600728073285535940649573411533318845356869500358099642724071162338,1350345450690151244911968732504129016873444,573444381059212729121908214996579454776363811024957197392352566960262701471948855493265165247867201176061,9634923838691924285280658480110265093972247039]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 42353956854240398081629475823790714424692309364237544942613651257253119996824915433620339032228440343016114542109776926321967921940379890199089538318203535531232567497970191279444137404215976742164298687002246890856386580930359682179613397164254221571143448272823353868296674253633826620726455420626183839476332621723398646654439679241551993979643231797166527238004488774831537868979365978076121226042811296043588508416219345381355033430365964365043257023076897550305115129524277545598450940717718412458833589274884563073741907995814545483767069371941253679311068090992446280867216677047703903873542843264183255238575892706188056341725502848083465678175152283331486921537144244259238632062348576625399072534256250314741354925218112023573428495378715262059407694956906904397927538019631324548612015893854179672212405769089252188458322957500290349179998884569052880072167377804380669882178810247410273644372910680004996089099398489583169314704560581095817545601623227072318471159566276550582439174552971117305235864699503672539689170697468688043890031852432862550615057201443857658481444061992911959618515572668431793927166565835412876108257211502696960991608185983758694545186303054871911836934552848513737216771401269020502334096693478139414758261650875896633421229221179803722345728523881625975523314348786097375614087134704908380118185479787363455782223466929804277140414752947978670821360768881232817981839699139090148605989044928797716788438130152000796594083017084372202252331535099600108284147409749587634943878504395786130347710228908083471891347447449448324871210498889763625619434858617812355138376190373619033488504496046493317456807719461713027220236154386097874315936173400262420210030651700910126480528975664247152318689902706925272149432335493637452830298206539130166711805246037153189628449857676970432632784801606179449564628368625833159676738373987366091833078212777936839017931059602975698534600094224633200363330877137591291629151328192414723072796318973154000566653058126527232960228082526257241960006568553004692024460689768300540134008672318076914932788762977222365910536498910897942347562615402645837608724186773606847904475654309256932341362967138305517600714528692121671051440294693877549956570160940032431306872368345216381090311938856300375423833021919703976922268059646654962141268778366238412198065517417694636737317432077935215309746556116616340950750694071735364208570232127069898273414349694875747775946692248632849255607808268988890047359043411114251853572115059714673908880399038044335340542288381731633832444729820415353780140452361072861484071353130029947766421741886509985246504086370049201905596600190937458790339813797935789686198701109877410446659359885729708540479749336840960569160738732583072628859048301003435619286587914535112362045802544360146196303022869782326982718900947510574877172821895090716791956007960769012227797396376096987672013429170552858351200277911242466040814065053619957989713159852361648691417049635719984882382715040488225379777882745619785273991801249709254739246772719755427221433193501544704068127141003458948663411019427267688799145226414100503018265808730187090517395556227304096875468183749217631337135035626820598825585834518290628639387788567046408359045514889297931396733003457)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3451292826877186562369540401541531448634282287063963664989792790037197,1897361958441785164376355110386888457668953005238805489452897173775087158340240153,28272896474680196894567851907790983922134290115053266618674458510152876967,3451281297096620918412291049072883787634964247118240234719007055201238,3451281297096620918412291049072885781720634056332093679116291184444386,127329805627843412513350459921270081894257505181820421874126352935969052416977863298696188,15543218856989429599574043175526441772757540342121568282085448339527043392547763176447]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2316762021316435851721571646071661584903438819594090235388981965030056685244025940231635302396840039802420881666275077569739828726596635371591050606396289353879100305936254066509558877662780596067402716080827123857914945104087273911915609346905805414913966872894383876125991941776431306425895494333036725511887054476283214033154873302153552195549747053568056423430569742564943240962583013580279086114331061630350490607965340809140212923075855938140505739002834248789929060726549441322152390740622627565272171729553176276340021486789472594096482469355524473654120316148110083677263316880388290118339540586012854497760484984803611532075467192157575581360507122816335253609563939254068754621601042643233990317396434496128127047540092387158252637120051094811297333932586678795345013154174001475180791979326903304423521356549067479118702580747976971132935556011764968568827266993257094958827332405886417011800418909538376692941772355867848634712844300527221264209133985174471369411479894758380298556230516476368018460603628591280291874848923947850528821239704303199041813190317840134149704403253035409234535603446832721323600912815398105780234644398908693489303591635085638224965430828690470738436630390583832247716046067138812315293931282337762549463379436202711801431039411609527559194100157921823006957624246125151798988745776232147614247985325465792782408982237299130776959845939786158920194525490651488568810722404831136481286924274866116943950128028837622196456748474550924809972418298337689141430119049582318686272894732852366525120448446930754012730346095290286523729392509958696015121084786169777845695272175018977579251604473825661684327610457363462394667670821104991345118997719949076458537758197471653650990721264674651536988506543534775602779301823736977998083972459481681816100299496511567972664532812347156169686420117287226006989222836847421704367339744941518740267971273421076732306193629862558623335734521899960972421453977375059073423405173711172257631289196779885709274206220953888593521069776658248388502951029404800736725878997748175640634780195706437792225078463406072845956913993526431307411043154660360545517465949463948452602527388121893459244330596368366443080647679692395463496523964190558624647766021956612878713702340146764590627593635309742747796046066637308733174054885840047344589877366784829553752652500723826435027745305036300016946074112949885836596570210796309525872027586484333869653095330629543874491296187519744724045727328914602927771474138032469830673325503929175347979808341738937996580675654299417638400222091385299801436515345883926767077280667275228134588296051719624278453996471636882242983761106665417054069492880063382795337012899012594324331012225310508174183907643497963309131703723857490472937849952)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [421298986461989858204625372201279759232783714636020988394026746898,3451281297096620918412291049002103059120071487174735959439594274866282,127330109584909144532939856324283982748671669226128785957086109206608630942650535804585071,28272963877831245168291480667877816269937419351907311359305065502461576306,231611567637480986900530270512479686923873034558668402428993970944936686568563,3451281304327940203279769627902339676102162463297865030987730025104501,84415795567535300005750229993537193078,231612120087279134088571188493231977533943903721206201354249208753954065663096,127330109584901907416934579223014991017812652715150612797641546834846931821414120881570938,421298986461989858204625372194633619253844628161666577542528550339,1897366487754909793194989351735399406179355904141714139484234901394349375882184132,3451291181372629241163498246572342245143798308421667379203941078058495]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 833150039758226445142838953327279986413581974841263432049077610952697765428827204242275817671192370251006804446778809329606896478368928566927263479632949515468009080581474055232112921314328513029358921972644442372271104763131027588578752318556532906727464000524929377647498883156965181037780003064756894575834323908564285907132723485305205131554140398920837902660301121114927322557801949250414823071819020439352566160166289557172528607549753364160964313592920660898251927403947607830606724825293890418825716405855774303264040301268403458553466293077265506731673021127198556993085522884264720794168110834822275497305839698617832283176627904430654105518206522520117166042298124887366047248481740532700797303531695359677186671380547441354211721591289122112737184119131894592128029562122387679940394556094297505587515885844404117928114475064584365851348759228354893583916000330750828091936396643961829991284936363453438869764387200862817866032704005129367324161841694875251676951425421537685677942938851436643683290623340356200905266638282882401537491753141335154093454089670894827973804625572616480928073345757570324335798344915601425654466606965697361485677060987771358992081132994644297876637624134608510967940574343683884778027346725110953846270833729190290108881131837883400801180343606234888748635008071293229422346254232970156784338588352299029327432776628486556934336928560819678618403335710403351839850946384956199547095990801284500966708985943913003159362138451257302046687154251562716776875707589476385339331936739284434421951235861485814056678519482833769762141236590733831655544207123225827101170112418481151979037979451408001338239074082624495327716915439910518427512935866801927160448899639640346873274972686504169823325341895308397686308632747327737122080940033019983099344375627144248583806713720133573600402639983338237050834837677963075522532307922884264585448004224139331326466783631211199246427423266883641834078237756554043338506446771694078901368101506048282816986080797741726643880660344800366820919858414470122371908350671022475165905132224934707385373116936802340348662312327149172022634528288669615557173388155652397596732907873000850001490283019345518682381764501982219048390558153832753394079903937029029633459810503172282515819261738559338595859865706860760037685534020950603519413278673213467686773310907213722140995983246855048578681444252610446511888251488344403035355822694001867188350575509191065466151590614191045348815056944679572374552542662313747788455134194194270914850954311908391641779720856877554004098808848146753592717837578736514310595109355592519295984046302176851887123891405164454512396965386263861248728885634907785863445826996299442104166075946987519848307276350393369758015926288756182936736065566701881976009288556202830129672985956551459716490658765079116950212441)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51428098933348371362869308129227736725315894556319431445628431,28272896471388183958578253037795137029476965168930818796934189056334415383,231611567691366323835609736801449445394609969485605264767053889120388229547544,3451291181372629250143695190967450075939865585576385980331199990515264,421298986461989858204625372204602829222268973908853183999047026246,421298987246639548480258116471113114005252258106366949837580977736,421298986952400404634007455666310484792415864884917623900450244170,421298986952400404634007455666310484792415864884917623900450244173,3451281297096620918412291049002103058795552933516309232652040207779406,3451289535868071919957456091603172315459253282386594331791151198029391,51428098933348371362869308128984317993125216760110530870298285,3451281297096620918412291049105550894859344572229825050110723433088783,28272896385815518563633488274272672930687020568960995350371804058173229034,5725858065822783264332740686365460652258633583180726893381448726712199961309011643150840460077886145500068760346610011547318074536243112006136260027269444618239]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2146577830021395387918254640292658015264574186659097120790383259154642549124847965299381358776084125849382484287602696357622126153982504287937107301478288498645557927711888566693786310009083623121808035001176639104143501370126750383192187847805184343336393524651884155719635390933794201005826616783354485701809631978315804204534555834056005975349633329101053560290542466476070987220578533831725253224314124078327377691002473667227586756248795691234732727163182081767429316262536247894001049507149736296497064624899963739039550553885769250738573335598531113452018118882899161532615141633871700396265772895968914066712934011422225788616133841736525122999052217456244715023927259532372482164858658401835716852587486515048170566949621070617798153912989348145745291915070978918506445511016557595577549915657882172400596914476170495876381788067474981746305562624162902927607051050462527708616588531582869187920138397041934177358683717211475139743104691753366900903037319484405475025135340227865816367726488034564561164265908627238856003433205606054567989839080863874539671063994653380591141937971298664547601303427042431336279776714614750599218725297275115606496496814741934123540820426144137654029058897550223389022484075669223961581281028212652023717010485687988964799077183429750119730046148412343682495526908731156192412547527763645452087970329711662660019077901671150392326602169697449916611809044911402137535765896955376595706281061073476220015106859438718259133997176167113876748744155839765175882784853355096116286620438186181869746083922032161925265758129099401713893122037491986128128473917302199293687240008043194032751344393542064749827545089957854592853154547666994901137383171679086622065311369110113868885485906928713466115896995548513875875252535289554220709694469281692866890169114507343589601547974890367113419289053996381247385468027653154701704892645742631774103234848469637496236749970266987727089140745383372563349992918448228716238889107799311319612664858746706635029249886278013546896652943858026810775071217348702033183079550459414630336895218233369405269595224632969527393174779611930256091362952859401457750570711670817950809952538064901861926773401354942950005431167205410055050525520895871320160733684769123858920463804851229142358701119994261220602455554984846765321710990837463991415483596575381037207018357304776098090554563162357670921212356427723743543175787519281106334921789766292976910197249601747216376135457780959380987515903337879057996492918279135280847751590595477289523673567472482767012368223535038517906869653383111231152935813188824181601123213299274166944105070553949219622095079455152272409274316977489821005929758276535888674327926892717506908146858695448603036012627970563655778264554498252937541074065778115618957811198956801121202259059791312952694771367573886847207359601837013132248899780079777744426667214516849097531296020354635344309405856)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [6277844108074752363631507339963906005020168061536930023925]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 502 s28 18432 (Replay.Compact.unpack 502 18432 1047127878195328584681972987286620144324644521339183910239599337676182106974713822474461867629794405727492422107395053981605366588144990090293012085447834567079034614572931178262619916763397011306996714960572647982963085113123499283305619662185937283078261277333049356979242831711938051994378520540984836533884778262984735152374533162096249638768100738922831285318838178195096559728714136977440200326445064644901606912738235684299450048508609006662983927844645656378888849774257987452615396951253653825964716920981944847111074813341128397192339133364809282734782941333767285424694679717967510101079296770522527164086500829500897315031449094726740586382064892212759213114368882825355082001545380234768505806469743186710205522614154342381059254149108794061167998321390138356960172877368707568016138414517460224291490619588121682508243456006289487250494681204844833581706057693390520907643849876959799887235358614897668303400495122529558503088204216696438752619783592905329034083234148624751677428198532198952102267091901408965380857438247773654646044681814989464918577002414643616501051614735750977125432651021569574901681452023061880359273852525953580978515383166840567626604004186115472563775362209175648219948462422333132070527804193110878156820630151483172076297599342564734973290479500219582309928714277189126437899991057566104854944455366417108683477043188119148306308092442155042485577363825896632111534384484077766034986151965721496501027670467380385374864735940648165591475213416337515219751858337631522234998693225651015828354907457188571286261287285354301577061141277148800487790957147138425069276966865802004776603607779923031531136698466348953042434301880063193924534144303512572314912754412851676536982300276187727868362016331631195999808930960282618769526477889046931914353422959250949540462858955306106100993104712899188444157963709535487963867199966608280149719875522983515711858924123857823877124381970753561034081261182610038440450950597292026289458965195050644129917653515333371790502792968611582863821713394974351577927571601633968556431356119919051708332028312424161293449202524290976516445449611859096779755477648945584590735544876310902280518755837032307446827533120511944924886575255313911373194109182875635828527666138374437508340560660785343001775540008360752263945123693982318647666718365095842450946956033254291291965372113863894769527830384444034223809480187155891129479430426567982232532318492300153316849383700026604347133044456961766145762352366953625033647178849008102666337236089738571693384317686858963531560328924567255085529654559951898277645262921160927144788586556938493449692007504742762279429468878776369344709813386610122531404325426756644533895662500646308157348038688559368176881027450311913745446261945377345545435528169236282014462902815302095905020907592)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818727134432853280914290693596844187529275771892560946003968 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))) 18933
  rw [show get s29 18933 = 116244402085899461818727134432853280914290693596844187529275771892560946003968 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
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
  have bit10 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461818727134432853280914290693596844187529275771892560946003968 : Nat).testBit i → i=29 ∨ i=56 ∨ i=59 ∨ i=62 ∨ i=65 ∨ i=153 ∨ i=156 ∨ i=181 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818727134432853280914290693596844187529275771892560946003968 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818727134432853280914290693596844187529275771892560946003968 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818727134432853280914290693596844187529275771892560946003968 : Nat).testBit i.val → i.val=29 ∨ i.val=56 ∨ i.val=59 ∨ i.val=62 ∨ i.val=65 ∨ i.val=153 ∨ i.val=156 ∨ i.val=181 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
