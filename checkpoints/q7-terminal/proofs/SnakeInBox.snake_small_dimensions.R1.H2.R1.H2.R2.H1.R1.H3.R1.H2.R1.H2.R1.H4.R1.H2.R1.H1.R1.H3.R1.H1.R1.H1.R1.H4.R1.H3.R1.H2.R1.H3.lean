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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 37935634227203) (leaf 81923079708803))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 7379454317793297612932) (leaf 1138699)))) (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 1187857) (leaf 44531361882121))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (.fork (leaf 12645793161219) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46730922074131) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 117110136283283)))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 47830836387863) (leaf 84023517546408279781031942)) (.fork (leaf 100615985488019) (leaf 118209782145171))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 18143619751945))) (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437539397651) (leaf 50029725442067)) (.fork (leaf 120407194820755) (leaf 8043618171440365453450))))) (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069837) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 122606352326811)) (.fork (leaf 122606352326807) (leaf 122606218076303))) (.fork (.fork (leaf 122606218043535) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 53330676293663)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 123705863954577))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 94019318472835)))) (.fork (.fork (leaf 94019452690563) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (leaf 24741763391493))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 99517413499043) (leaf 125905692565667)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125906229436549) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005875314855)))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (leaf 1384489))) (.fork (.fork (leaf 57727112241161) (leaf 57727649128457)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 97318121824421) (leaf 101716168335525)) (.fork (leaf 101716705222823) (leaf 128105521160359)))) (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 58827026571307) (leaf 32438613270563))))) (.fork (.fork (.fork (leaf 58827831877675) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))) (.fork (.fork (leaf 129204361732267) (leaf 129204227498147)) (.fork (leaf 129204361715875) (leaf 6862972516324592599178)))) (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304007577765) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (leaf 97318524510375) (.fork (leaf 131403519221927) (leaf 131403384971431))) (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 35737416622097)))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 35737416572945) (leaf 62126769446953))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 97318524526761))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 132503030849681) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 101716973625493)) (.fork (leaf 134702591025317) (leaf 6936804533563976614036)))) (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 7010591510958326464662))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 101717107974313) (leaf 34638576050203)))) (.fork (.fork (leaf 94905178115550791936065562) (.fork (leaf 35738222026797) (leaf 35738222026781))) (.fork (.fork (leaf 68723839311931) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))))) (.fork (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 68723570745373) (leaf 1564735)) (.fork (leaf 35738356244527) (leaf 35738356244511)))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96718788228420168508112928) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 15503909063) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 40136939708425))) (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 57729259986953))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 119311039013063) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))))) (.fork (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 51132458688581)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712))))) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 1728595) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 123709622493385) (leaf 9150593986187843141784)))) (.fork (.fork (leaf 9150593986187708924056) (.fork (leaf 122610379350219) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057693)))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811278492) (leaf 1826911)) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 8265145767599913156766) (.fork (leaf 1843297) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (leaf 133606435217571)))) (.fork (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 130307766132933))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 131407143526599))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66528037642343) (leaf 66527500754985)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 128108608659625))) (.fork (.fork (leaf 132506789404841) (leaf 132506789388489)) (.fork (leaf 128108474212521) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))) (.fork (.fork (leaf 1925227) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 68727060930667) (.fork (leaf 62129722712109) (leaf 68726792478821))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 139104396091627)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))) (.fork (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 62129856929839) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 1974385)) (.fork (leaf 62129856913457) (leaf 62129454063665))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 9445818464107210014928) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 7718330451) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 64329148571733) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727329366109) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3408145))) (.fork (.fork (leaf 3457297) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3408153)))) (.fork (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3522841))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3457315))))) (.fork (.fork (.fork (leaf 3326245) (.fork (leaf 3309863) (leaf 3326247))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3522857)))) (.fork (.fork (leaf 3195179) (.fork (leaf 3326251) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359035) (leaf 3506491))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3244369)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3539285) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408225) (.fork (leaf 3473761) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (leaf 3539301) (.fork (leaf 3457387) (leaf 3211631))) (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313))) (.fork (.fork (leaf 3252619) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))))) (.fork (.fork (.fork (leaf 11275395112) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 14227767303) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199)))) (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046757502) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323)))) (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 92368640737296) (leaf 94567664025616))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95667175669776) (.fork (leaf 9664323600) (leaf 123154966773776))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 92369177608216))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 10201194520) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406)))) (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 10603847710) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576)))) (.fork (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (.fork (leaf 11677589550) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14227767375) (.fork (leaf 15033172047) (leaf 15301640271))) (.fork (.fork (leaf 16107044943) (leaf 16643981391)) (.fork (leaf 16912449615) (leaf 17046683727)))) (.fork (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.upC 19 0 [23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 5 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 20 1 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 3 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,151735020720138,151742536912907,327692318838796,433247582588941,50583172648977,332092513292306,464033908625428,340889143185429,464034445496342,393666775060503,94567933251608,94568470122521,376077273894938,376077810765851,499224186818588,57720213534,62015639584,178140481753122,160547220000803,230919187501092,195732665831462,230917037920295,459649822396456,477242008440873,512426380529706,477244156055595,512430675628076,477242006474797,512426378563630,24430153775,398961164933269543421546545,58794086450,63089053747,55033827380,63089512501,63086891062,34536232497912903700536,178141555494969,204529834561594,459650896138299,486040249208892,521224621297725,486039175204926,521223547293759,450852653797440,521227842523201,486039173369922,21745864772,25503961158,29798928456,21206896714,32174977212080062009423,490440443531344,477245765029969,490439906529362,472846644777043,490439904563284,490441517404245,486042931925078,490440980271191,481642737930328,552013629591641,34536448719079703908442,244119231500379,525629111111772,525628574109789,508035312357470,543222907768927,525628572143712,239722258862177,244120305373282,525630184984675,521231601340516,525629647851621,525629646016614,516831405510759,31947657320,33021399145,31410196586,31409672299,33021464684,31947067501,31946543214,31945494639,33020809328,33020285041,26577834098,66311590003,67385331828,65773604982,67385397368,66311000185,66310475898,67384742012,67384217725,67383169150,60941766783,56645750912,302267762492004626020765825,274910391472258,266113224183939,266113223659652,274909317206149,274909316681862,257312835670151,556418657849480,556418657325193,556418656276618,538822176313483,538822175264908,538817880297613,279308438048910,266113761120399,266113760596112,560817241297041,560817239724179,543220758712468,543216463745173,279309511921814,274910928015511,274910927491224,274910926442649,560818852565146,556420268658843,556420268134556,560818315169949,560818314645662,4107749085576597664,30507002302834934255472677865918625,25962752060549764190503218990452899,3723878398533908715133967536293,35421856273850892062890,295012731564574974149791916,311907879299243541086212271,23909610725211147210928,2416152754,4026765492,6174249141,10469216438,36780085432,38390698170,40538181820,44833149118,3490025664,4026896578,7248122052,11543089350,37853958344,38390829258,41612054732,45907022030,129756063437007,129756062912720,402469848453329,398071264547026,398071264022739,402469311058132,402469310533845,391704363136410020340699350,391706724319651455163306199,33650536567599693697241,394124871286943072905269466,33945864629959086248155,191337842970844,200133935993053,472847183614174,481643276636383,468448598135008,481642737668321,226526510551266,235322603573475,222127925072100,508035851194597,516831944216806,503637265715431,508035312226537,516831405248746,2357267556681259372349974155499,110874169581,37635807919851809476849,93181881081063554290827707446968378520659747344628,257527913381994995692802296,114094936314,24339961233939865276169993920581883,473913975381508598435877116,2476177510334555939557612818685,22068380863841420033864592079065342,2060145022143449308805405741311,116243075328,291385511383846930658562306,33650536567599694778627,31288614639056880046341,3268312835528038054057002471687,291386101679666085457367305,102286266634,113023684875,297423793991242605182685453,3733781919438559667069225144592,28042366043830084112658,102284431635,478750269027835068952154388,102285480214,696981374102783342633197795423551758405912,37783490022612003590428,2535609512110016986025940717855,295004909280271238586568993,308304126367774272855937314,2525627403204806843238224007459,2198811231504886504404969623844,113022505253,102285087014,27747218134252147839272,2535609513438380717716632736041,67797605706495997883648211980384342318,309522645683378482124132655,24015571433298488652639064568369456,302266581756288517379789105,105505788210,111948763444,2198841456864400492345567285558,309522645611327497235796280,10304702166201142054406405964435772,37783526058004213338431,102286004545,111950074178,2535592586410618522293267632451,309522645737421677652578628,284130628156466261864091973,3525797111177821447951515521350,116242288967,295012731672674566863458632,2357267556681259363553881133385,101211345227,34536232493505190302029,297430878405763610013012302,2357267557714277038278685790545,2535609513438380695724521132371,114094805332,2535609513438380711117683921237,309522645683349892941975894,302266581756288516842918233,37192960000856571285852,309522645611314291016175965,37193104116044647141730,36602664210315653419364,70456386216624323759461067773664432489,111946928490,86177124715,115170382188,2436495720376259463445487063405,3367340786149004507199608328558,30830530399284500837729454481379695,479948568225676996370370929,101210689906,479958604479581744309408116,400169500385016218778800501,70457359891139638563532955323616924024,115168022905,3733781910583005487027845075322,308312981777792938081489275,22716853402797709424417319644860797,114097164671,115168153984,37635771961429442105730,2047375332365407694500056957029573159162243,253228318989209752806616308309103350153,27585315141253940271372237661835659,276871759909884336914338190,3723878398533908723922275438992,3723878398533908688737902825875,1350400623226967356942505512586711093481876,116242878869,30830530399284500837764638585557398,28558900523671824005096054492926359,1862074615562820714623477649816,22068380834827200363113491885986202,102282858907,3773352469772257303688145932701,23041728506161468258095874416710046,30506011840789780536692826153062815,2337458098053444064108645585312,2931643918988356115240303333793,3763492480381408725488492253602,31289353326164871647651,2069166696128345225447508863902661367042469,213351479155282403686396023352931914155,3763492480381300654490599133612,3763492480381300654491941310893,3763492480381300689674971222446,30506011840789780536712618435154351,111947452848,113021063601,3763492480381408776077034000818,37782660986402049462711,257527470516024240295743928,3179141250915274771736566305209,114094019003,113020539324,86176993725,109799772606,249922448552422044946299815446302036418,24015571418791378817272311907094980,24015403004543193405155310282772933,3723878399419406482655862362566,162184314905398927747515689559831187914,305885979562621037255627212,2416686261748444168401519415758,116241764815,30506011840787714231125196656087504,170161711576679084805504472804367372755,34831632655246777520597,93546988859677820255383094601258430273945299947993,111949287898,276877368242553078756577758,156867484428278604078075700368811659746,10385831803401509767735200621302259,287123632921345234632269049637967237622,2436545287220325404174139560439,658865096222756303902391921652823510094329,489630011036498777707057659,3723878399124258614864468775422,109264081407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1366146383358449402660685571489098766491174614427532451393249664126006321465423358999102732040100454507416695020381519861342290862560984943994402352004686926645900473820008615044628610149334261579242622299364929929193590877164842814530176967307795391017410042065378661333832130531478810786034190034576753158708554413002006994653418728889794115624538393685364258447222829856597640335667558107130845989902224216631738247259213753638320441866201256455071637106749628242468752392205396563757838795946780223138181313938088308477153391902280431681123855433518716376416127380146018335028557504507442732599939144807247191113759959181749118156849808869982136508534329648052891383839081253326953794208427035729739656674150038303396296277411075059387141210092387362217541679849803767077954573736345188218887100271080161795200042319174975411592323852531222561478672296053239160728923300130731122017109097002156069905900782950260103980463559912120101124893606228789566403418940984558781788778613634039656567274983944749355670467084788118776874303210512787100831772401387267547533329104257099970055194689903519390054283692273973349141408927342834051498874464881073971253632690442827960758083941838211372803131240935552590155177433363385845090564013651872053862243236172112313343587247127398085591276481154967564217046928166436659264991974915835463169526997026368400486992261898486449372960511607497767230386785688754545981748751140348814500280934799699270616738491532070816296595943865330593423316212665943354845769854968059221076595259731341834213386376489443730723201526360288944426582024553507030042640875455389701365869178942916643245584985281427552145001541955424307707231032284091656021096179669098536727920643962337613699462640222287232176792925456932001665155261021832890639352580435834610205405274997457807494654570214284135888568057848436963674652766617817483114050253143502298951123211628794920080436608388013703527764459232546070359343728587586379642680591583910316063819766032207870218689267476061906354925419002229064734684229996988956822187458084189398689775570958238811883847416031126775134024775557085531840216837741521729708807758119976100987543212010060039736033104958811270930114995450025271691531967108716673492509440594213084065676873891994648410555548125142418547719079715472636626849503802063487355738034672041870028908081897067093678091368380503939569297981244721353248127986879570835362601196986472443475625683309323556337412133151892896272117884139994490610224043717690182536799506468815034212102185461550658135150688618332984264635057348976840358530823712532081538771608912744977420080277074497978950583766444939424500314374500562693759415306985795721821248050487365196649621529976528870507859017336434429174464042305517177685402869166362670353572896564563081299772598479767882970230265645850048239140481488057431236942445210034824540945187990197597597776753399586809446686211104775869059981105338431289315842891857713101244963672527550518327813382594410708677853633308182779274261452978412730396652102757438190665471019062171993791499078378284636982844459654118518638286231916627704716280217454018661965895907425612175905841097155999675865079700101553066983137428282024562435133118741051720901293928268617401593874422610747652104553581568678557679788793635370527014523973765334401283671509789171656177940002399249537875988023457793936967987024207256980819596459889043509293014546169749621606508640018564332778840117779530607243960817319654299169188477435333339167206675831283678437610467924690858987372550824703960079625043137731212873038872986516290470061373108977058258912257655767430281759392948412954259474464106298914622690235113058179045237993486703492040863398917324408146281981494810787653959093917352586550174524823089975501232625972518331415496426263504187554002795968331643174754052516209589519804784824537046696327793589035752062832993452606275168342598026935532371859576482600583429339978646703584726070560435272244241079942707177294817909505811877834983787283681201495629259959596275415096045991297534598858594355788357719331907049853053523588303083174127069192210387407235971606038825462993559819811070657169694795095399065498415747320657155883759353843123784343283078015594429070400445315764976224173434078210)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [361484464525216039005655553,32470161148251430588931,99063206404,1377629194593440915545604265296652741775877,2047375332365407684828060050160025454383623,454574999821002989960434185,37192743583977506771468,37192743713720954688015,304674690433802035743035920,270824178197649944226861585,696981374102783361978372380764608531010067,29938104371886057809117016161915418,696978714916565614411619260651752140182045,5709649632596505552877699659038353708949836332,2047307543684803322474475808341795255128623,454590495212163078945509936,19959772940113096557003625862894130,23909826915584906826292,302267467254038449236808246,29856974733472189105270564448539191,33649779844097590301241,35420667275173707649595,36601258895891119215165,20284846164662158320711406885868096,23909718829193849737794,33059484033738884518471,4540129834176254546,32321614270791040504404,3763492480381300700669818606165,256314707179050564649095766,295009779797257605867541079,285338963446067922303619673,37191554706249824997979,32026394321216353145437,37486702611429177889375,470287197922664710911758945,459410703171527897864082019,22717170333583424789525594193957478,680637185043761743939122031412482794525287,30506011840789780536690616122511976,304684728561435151883965033,33060384698677232177771,85080734133505069652937873131429991023,10385831803405642649062245852811895,2416724951802412891149093474936,696981374021653709050014098948264025002617,170161792765760385064104418897150448251,170160656940913015035874945830775263868,20771713130453647339286474660876926,20771465502551238215948732070728319,170160656792329983339684554143172498048,170159358708222711125853832141835440769,170160738011124260765856497903547028098,170160738011106120237734411930487853701,391706724409732243803738758,3763492480381408751883483222664,85080409446555291025279223808734007945,188758245818256041771140290495912907403,85080734133499024581226028607584113301,30108185147923100734102,32174472685761461818007,34535655966782998516376,33945143970446965805721,27451890065298370400922,34535655962384952005275,29517817271173190390428,31583672463447323906717,31436639013189729227422,406215605132538870822867615,360275537912893099765469856,442485446296811935570006689,336094070185633119124132514,355439244482743809409618595,423142632894712303955415716,406213243949297436000260773,295005647186089374683271846,1238086331854510674207962862247,308303240906033340366492328,279289906697023172663087785,1257898213499503969488221246122,3723878398533908730530352501419,2476177509596668168808595821228,30911660032861337989466484223644333,35049271596843900279592537636475566,252583825181264243213455123230047507119,493256788495342665231176368,4209114615680069486109910995634,4209143638755366494641562391220,113023029941,105504936630,475112864947218479671546552,475123491568991181428036282,106579530427,484794307758040261008233149,109799248574,109799707327,20771505121468789300688772946301632,20771505121468789156573584870445761,20771505121468788904372005737697986,20771505121468789444803961022157507,20771505121468787679388507971097284,20771505121468789048487193813553861,20771505121468789084515990832517830,20771505121468789588919149098013383,20771505121468788940400802756661960,170160169955072322393964285745093874377,170160169955072324755147527179917005514,170160170054124457287301640017537766091,170160169955082000589265299874407879372,170161792706313871307102183354045141709,170160169955072320327928949489623634638,170160170014510376030097413626727862991,170160656891376066813306240728840377040,170161305928483383666903922228957385425,170161630447037042093702762979015889618,170160169955072324459999622000564114131,170160169955072321508520570207035200212,30255578934535570723541,34682797512225863111382,4863988760683451097,2535492231989183289256694354652,36602663928806581244641,32470161148247404024547,1393962747962237240716470127823207800869607,9817716331555491812103613364081386,295012731564541987458781931,295012731618629172310708972,1393949452355419431051707865372141792629486,170155301622100186858751759426258408178,24795342688717003559671,285340734711818984811041528,249922448552422044946299815446302200570,1393964741479623212185920190056505793057532,454590496815459948310565630,308303093296032159240262402,388084079742198385351594755,1393964741236194686495295794363969602163460,2525695107773648276458404778759,421300393906068208525788443032943748376660290101766422396451787529,2416739461273719756116578145034,26043881732822558899625518589285131,308312981777792936201655052,140911798570541065353197898586057904909,93546141333326383626374252750993866877960453985039,3763492480381300689674971222800,270825064199759061132022546,183777976401605026627982099,249913038346299138246847887147439756054,167502525477800362327216208234809529113,11419255706391426855921404413222686168708911899,295011698492852656843920157,696981374102832883205835612903788915725089,696973397598874853089400212353379520746278,3723878398533872701730917552935,27156778182317086839593,2060145022143431263619228373802,11419266603402536300659314545545192746965111596,19797899951356633096873553030189870,20771713135289940895540951555871536,6277865081356496836472539883787033286873121141887642473266,37635879973039207879476,2436525944407211570107343934261,1125555035717727387621891896995810424908734679542141753,295012731564508993519981370,2436488466673677744489534296891,411048357058066173695497021,290175256011325970941252415,1388519560130853821529954436256943968490304,295011403164785897793786689,287752387290192794472387394,257527913490109977001726788,2535592586705838537851002164037,2047364697973484414159784232609026472022855,1125556497353071173110957263502353177506724345344561999,3723878398533656513547049145168,24015571418791378763220315990954834,3763492480381300674281539539797,29856974723800044570495395517993814,2387020430027524740010880668503,279289906678997778231399257,170159358708226337903312676029359559514,163513705180270131314024230653755331419,36306615475246240863069,20771534851375054020843461819601759,37783490024808610927457,309522350535433726526886754,305890702469599640033039203,307100218566825491315856233,2268127411667122595333709861738,357857391305911442713318252,10223433859156517706547049635320686,83086567542033778560863185592665510772,1393964077190223101552024845132019602920310,4107742508908417911,213351479155282403243602101392794981240,295011108088942715088802683,45677323562231731524274072920384882694458347557756,37045314008291889779582,2535592584787124932802786136959,32911838036754411623296,2416724951802412882353000190849,2337507670653596706381431477123,295010370201160965587342212,309522645467177110828192646,37045314001677369774983,291377246143254120304481161,2387033729982698209565729756042,20771633845469110795867285406716812,19960198799949681851031539308761997,1241498960396014916013443466416134324491153,93547078024540339734841287732662351412202756215701,35126023839124121129880,766337663043072100898384774806081891099180478144287642,297428959638095568348844957,2357267556533577324573147829150,25962752021863400093072131648689055,766339855786351414540032850876911668983846279174362025,309522645467170511610942378,25962752060549764262578405214032812,696981374102832883206426034821534257517485,696981374102832883207163850541287111136175,2812770241374834219821772182448,35568511494295473492913,25962752021863400093072132722430898,35420775183421598569396,170160413452943216847053412085891175349,290167581445112009000784822,290167582453918325531743159,295009779833293012843762618,276876482852898333780480955,304684728399169200084915135,19311171596153290128352630305919938,291386101481408735602807748,30506001937269466199600823354561477,28883300220580402643788181124977606,229723062631075845329589192,25385746407323602490314,3892234614885201898028365321164,4143813095423579085,168167626213903181131345639724951933904,3773395991840137655824617051089,85080734004727866412416634278225384402,80427868191265314913304215336900891607,3423140386208715737,3763488853161210035830299431899,304676020545159103629890525,170161874004295199505620289887570695134,67798741600669224645452894423341994976,3763492480381408725489834431457,11419359161536865073894852763193240055334147042,3723877189608053051911195857892,24339485793635942417321298967958501,309520579431856254428025831,1393964741236194686488505915359767588443112,309522645683396074307294185,36602664199304428950508,33059303711606328693742,766338028909010711052990292746636551750785530372920305,80427462424200768616662332784906343411,270830820106540948193809397,37634781048553328579574,696941492232277942986023552320022304396280,696981374102783336583550101968689448752121,28558900518836120726619945607926778,23123214745057472890819718314333181,3763492480381156539303864472574,305885979526585640750289919]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 65866527086105321924113024797107453655074127532007725228378723196772584334944970281561395952797022102086552297689284996728170680904153293143737622016620158231820369023400543277581078223435051863603620408401402949045563987759390059680749037234509518581292408082473442338914002658376319068674479566930526139288148367674757945674333176986986085619499316899996428461970853586167202251290371034940636547173453109123960235976408829709909755679246666275343570517671039467888825308156484639730219512552231314803693627713670462929076228374068175398202070424191603885122425527963383515535478652457203431409575440179415401720415947516118270457965282664374398221394083500021259200759367316692081526547035212829195866472751479272188906879357516430295349110122030166990594945928536698454542648165080238346198896224193199753384444689412103369251283524759306435758761600622093805055725748650021427127549854393270268411327421767196119597460141915970092420952520722438429551200868200267861395340178655986450523952434341680002054415251816344792734583610172429624923537098646701752595961539794672770519060977927626548285132400439492400284604236638944092932160623371678985071652645873832225835907271726821182884563437304225318834496948138581740395263638944256480107722218361845672591582854944587699444929002230622229250721208437318308397600719026091335717866351346423773606667101625689260196589466897362906056446808388402780444109220912773771305219832348352162657821523299165217791812272126391950394194093870260354538588590964894103991311850382050304698729003100212924360800468270026208269913605276978945077727185713042841732739154405443024545288867408671591582528645112921586901640163005815008019865667961826464265971785266679620193101884647890688910436333214637344970304112678983611577528630366318312338625478236330912500635195716483596426407694342090354600656464866025293809632605763313799944726992802076785363984761757563316085705389207413286914433490384368601171808627107253178127870925158658619238183922143076597832539084891931921643776931822285193559321718558787897834143990484500662953112883808153944249592431483473933217585028549330595845107588723830092365246270665012814855719931117607840701844006101174740444708350442212107214398868383694968369883759904190194394665417138884002887291468750656968411499519079386733088218741989864327234855216337010864257483033484999471914261415159504409008899113275885247011283453918759186561812072424770831297003604260053491229545295851417310482222301485009566668026460223977768363206854021204924672893429646145374691430331005183478584682889341626639970562953022579721878325140313108502200637261423323914447473299289949158404286877660195925816172567960899640756705885476584552508665785931431280346736453326840167618197891534381452378989056661863861142950523987372874942228701487534624315860986486322418140316166847642169182478461516904013939693299657710664801755769073530221811803928899151830534964089335109870987297615584410510246590139397489587698409416826861330922386311528607090961816111483713970990310732695516297240520502213462243589839900526638201928349904206226925582955886594285354644849707544609326991284216026971429290123250365385068582976843619499672147010097090303617484609791944970916965178870744218702684906448934872149591497334604557477844757505878635829843134690391274376928537725467173770563108062882871498730774634384654232616720017565753084770652636825453655753187280404830560739760336310510194409460845188832256349350306478605011285143592691587972522207339018685063683663054981986671020109442794068794909739472167754169577396747911703340610954872404731528455425664793668173193758882879968645370910936075980538763613748468246207358821511855858282258139597872210522649917848191227556665165547105966784686597012021415260939248351941095773697014751616237162435832335970676032242269136698999085825054541211230124498845615590258241634059988675687385657560747648015435486951287518161745193547439210786238104973)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535609513438380704522493203457,2387032521352044518912463148034,4288379048182855850182652728323,2535609513438380717724418380804,549962108707949380422198944963818795701259,11419255703732159567950501638871307770518148109,90473403406,1393949454708486019493827069867298473743375,1393965407391774560748002808944801324307476,2357267556533595338971657311253,2505877189469289026185352975382,34979170576848733148183,2228543553260332862892595876888,2228552017807249618943145874457,2228560480287842803958927627290,212694653870081251430629978591428776991,5040545601560716992998840440027482803316921376,2377054043947056028433671001122,766340951689522952759107597029388698660185561011950630,295005647204103770776638503,295010370201167567222084648,2505882018383210803498817295403,33797732162838648165424,3723878398533872664338930373683,37783490022612004639798,3367337155682124784364033807418,22717170344465970757331703403484220,1393965406418218886467897784967876902229054,170161711646023070557388099537879274585,24015373314535170207209913720804489,2307771719463963998839428748426,3723878398533818623342425707659,51428246220545397994023937898820716370267508200700315215762580,307088411101201899805119637,3723878398533602450560311923862,116933333724597178116238984825139495062121455850648,3169263123504034417097611056283,256314707251099346485908636,3763492480380742148762907874463,243021246520722781740602531,3208861485036234814373688153257,10142324010852117916111627854058687,34156845574283226654767691946824910,85080734133492976262689068722957358289,3723878398533818590357076350163,414716969409733445880370861264151471970578896241571606586320655731,10142403264407387631154403240318327,2931567749578026543114636858745,299847400960540079474611579,37634654943364911502716,36602663981589582615934,362693684952237913229596032,3882326258719940343936451810701,35422018535405181605263,299846662153929443692811665,20771564567973247486586503565251986,272040779520379029367166356,37488324131594596029850,1393965406986096644813776554285277856503196,3927605124642084254,20771495232457503242348195605222816,35568511223815076058529,170160738050725037788260705617569486242,35421856282648058959267,170161873905297483542840071509698778533,27451944108493899011495,170161711606399317892221828630811383208,31436639006588096058795,170154327907976842217299535903844046252,47815762257045511869869,459410703171512495842432430,276871021877967608932832687,2535609513881102575493447620016,308311652477198167364375987,454574999820965605759784372,10385831803403870950976639739401653,2436495720228649453464509322678,2416735833905839001066553906615,10142403264408715382376749642061240,3525793483957514632296224036281,3723877189607999037300553323962,11419288347575703264359220224091732591725352379,19797890003100454939208970683389372,23041778053986333224013949181924797,93546855044316263777540986589793457496374015104446,19960169089388443691848181800867263,85080409535713575534448336886492698048,249923746626636680276808656936198346177,696978714916565619247322701264044680156610,85080734143412215417198796830121137603,80427705813114802182217774076443366852,249922448552422045979533735536020297157,169496854308714830139764693340192052678,51428270740480995586834558011391080314658235491492612571764167,1017711554404873293105251045721857102048736365873599944,305890702577699229794440649,5709671416650406791040807536877809832194741706,170161711606399317893843128895785506252,2783043960411833435905317672397,1881890119114936044385561155022,2060143812922481788996877981136,308312981777799533271422417,2525699945690716108436011980242,6277775264770787490795330382958904949793135037429691717085,2535609513881102575485661976030,32174472685761461982687,11419255703730374389072282745377656591406175716,37488324114002409985517,37191734672094975071726,37488252056408372057583,3773395998924552176819246732784,170159764396024027646648339547236963825,35420847467519326852595,307104350925728376260302325,307092543171918399801234934,251482546378121309394867703,272038565226472660842092024,170161792765760385506826276666179687929,766329988196917969412409576140311334607930800355415546,430393531643407235837728252,170161711745018368226221562054090167806,305894244658847940010186239]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17165807087593187018291074093234829837412663991857158598938798598978299018798079191611000101302884730971403720872274493564606510230800418546288308183124995601718300145336743120834969420327198365904727117280141798588640239962050030449544178525065777063321870298240112933884840011150403234519422940888212596616702660358379756398955904185418992148321616377829075867900432675916470240284801634940495871580829898225212515525599234064109924981125331959375100726952590941324641179675633509030009109471180292547637277335166375968426446889328904739085124577699592462338090185526642178899448327485054591951614269258226295150073152315979836753457245977306969061927858175213170686497559402391389527973113984438382322580566502601230680047169627676665683021741088422040649939220116691587348440592758318312632445274950542097964988048088584147669643200702544061637090488639155638599803974411374237491288162454101862766478118147019717797400926793609590742291961100830221899987097189754943814594184287286870372993087863182487266499211321958068736113360619123687907943259147278153481624909709383791787468706165512677693589808410942851344527495230060139572336589925095604282591967666992254994726417351729852506496682815861484258157570729712409686066567613370499813302164123691120001812452736740799373058938687842692630341364091039871877742809379312962438092765693034104189694499903890616770484807186554897900703981673739558814391579262219820788171479511475234467748077910616118433178171006594779320209332163443783913678538956685841826478030398977760006268388302856622865346184519923012844611590302709209640459195561496988252947506913808885833782771462893964825477766094118467799759694270278545810979552499375926519542312583554785244870746192878077091749767792557780135041602420638292354560154428441837669755826459838878840640869082270762849758370564613460618675239258449534628289643772140160859032622298807730246384089611720873859321751247617856445466027598484836266514695221289250364531452105380850483335397193376935445284730610712581583507087660365619974270075614478355816923976520288341886511225373815102678224150292905522733702802025546034938870085530878041310920612283893267457532575208490963748586639803862068730340920843083739517437286941785140407923297109999621909826735888266040279553632545989839863584836163534246076456608381801868508507243552990215983826095739825788058580104108177107988726215659467033958265666515262984654288153049869184826755468416543001199433466301864417136819143091626555865193804683841720102285325464111385716691630958737717473036323048506695951409936612415121542688328431422617548800909302940323277531841549255982093287438857662680656304706523643992781142806347884638263007663363576477944718629960966529958375897367679919274582900381687539513511539272329049881214019408900984544113083051200073101741548409375437559713877638338691017148483021493978855446633219051678859714477251722811204795763094466013239128618087812006723203354696152485181037416414283139742964037414335253196660545589902977764228127232170632667436067409135318040340087736556866939590350376172340771951578909301792662709381878147532079955062434331417830967485544901401912763066540917972147957113710499577752993161325810096155155377372499241577462266966410949477899158229475686149432956747737836823771130601598887494654725200492464079019304932341482730572450)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19797890041790804217986280237176323,11419266603402536300659314988429180102579688965,1938418523693103515270380496212275793892875,2525695107773648283055474546188,2525695110135119790055116445197,309522645611314299606603278,2535609513438380704520614155791,766340951689522952759107597035433327758258706885482000,285340734711847580704871953,299849025319003227543574034,170160656792344491187389692641651037715,309522645611292308568741397,3763492480381246611295070230038,3763488851832612105955277444631,2436525943521749829174854391320,24339485790008722218605243905119769,160191284663678515975019082395018630683,2387033729982698209564119111196,37488252056408373106210,307102579966246305322243620,16771401888260292861150222961879115174906697261,2047307549851606683909311738355254868842032,37488252021223999968821,25680894486230087538234,22433835080338885350972,35421784130494945859134,3179155757435102593695609919040,35420775183421597587010,307103760629918017554519620,23319422911065019684424,35420883496316345816650,163512407106055497606972960848680130123,307100806844889060970698316,308312981777786339131889229,291385954105731089848112720,275658405358227417025254993,2416716484893934514337260672594,2416716485631804297076852037221,2525699947904541684425098729065,30830500685095895032000235791357597,309522645521213707139389118,309522350535468914121021129,3763488853161210035821708482250,459410260377623521054332703,2525699946428766116524559079201,28558900518836120726630940724336419,93547122669591535224434733190610038223553427248932,308312981777777543038867237,307093872184388361979369257,36602664190497865635627,24795018356958080571181,295011698492852656839759662,284129004662733820374685490,51428246151693690260904745947060075878300137597836020469897013,3723878398533872686337485444920,309522645737417289002293052,134471443490243762224105332146567265596027457279806,24015403058946036005546125238114113,1307904426612338263498329685965910154205014086291654852282194580357989542535642500439531755337,12283131509173028587730559717876470100211703444217361785235239632535653693716230638297162361771857,100622078298625584302794021706964998706089430699140285846840033947178920303748448646011508041902659412,473917517606792294112368469,1393964742615557000705077582903957959219031,307088411101245885639858008,2198841455831238706829390714714,305892768649057673128712027,93547390251309998361075686321169499015072978933597,1393965407391744840514915533138221965612895,1393964742372098755983945564669355742828384,3723878398533530359980925163361,3525783811222792113366019250019,305892768721132859352684389,34831578539474889774950,2198811232685478125120501782375,1393964741723061648652186493373140042618728,1393964742372098760820829434748589852956522,13203337079074303982707580187319912801902925675,20528136033821026698679510581548908,284124281611710407660214126,231611567138672606211101018381363730711418289294891384329807114323938240501615,646734719126155348489752520323691091675719959650962226789470050160,651671232798118966616217427898614507792687206085972001789230094193,646734719126155348489752520350942456277738998489071262199184267122,653316737355440172658372397053920493695650903113496546242864486259,15543189159936049070746338153621618260285216081453876005548176413666487199158306543477,646734719126155348489752520363571420460465555554449424142174164854,231611567138672606211101030359831685569615262854324543937256177061379514242935,169105443568487394381900710704255738923889543408107098556553507704984836583944352954455928,1897361958000005990081340106607342063572638510244684415484838135837140950383269753,290166991725762402598557563,295009779797226828402890621,57052284140256231302047665704220365379907058842438933756680069,20528126117000019642682364625033095,22717259500327315715018478680938376,11419359161536865073894852762886995280672954250,156867889700095795934810904444203833227,6277808205556994146066605981791766034162568698658088130444,290168910709783553533024142,299840317266700586930935696,24015492194255641885658020816918417,218841106670827722264287123,2535609513881012422126838650773,2436495720228595412470688487320,15421809458305941386630167225933840861970648791789064148895554262600161119714480658341,1882536956050314151496388774153852278345485846974726002004718943980721872166623169,3550987645123711250409856308609339763749129056659200144077927450306464085772465138488222454926004985898773886705901279206,1536052456326532879065121255511270316067161704521107903630181184538067133269597914343993546750,19960258221071272311300966033594367]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 98703096509701042357714554823774170272055564385783175405064341781061424781235729274772060196156455963377663993045560581445258493617147655414350072880527126662411729531729214693479038194176951151369487793328082215511122004748707151002697939563313752926055666941131385338538785128459543138702716308602835430756565691118174960498920127342763810451120042860465090245308407112169694851316925089953334379784255436291258617910466155897668645300832504949253129753923512398418509759934650333316531194351831784034286993655240370478529599476999660246226741658757389347356336521842972114694625116858448904079834007930412978157925389907315362549188913581926069811481805132487146017145621876693143934787306153848215603712428794070876099607859573689759323307081495253613334689763783676203387224949810968467401258748822909295947049779139680635365700226890347581830853069762915952078699814680445415826147825371431060360958980946803681633381253572399233695655215571774567502600706070372918005054412617343346418606402908994701047498739797367039200417201526598215611730971122928932662439615957187005902553274614942698246919797788361129187840652195365201497785297145689550272877202666575911258275576482864538522468439457074186118743632999502121755854151195367351429223503532391254289271208161376381798923503551227804653354519374957693544559193859601742539627610310120052587447867130065312464288338727325372607913232261616274566276708107652555735850450519056666513498948299782956945013115244939660428629306813439201870661695879040748424129751814193600232573031004381984446873428809508924747001673363796274072826336224607118829690823429989264451258333100916926800702412304307290100710618053387363810435013001117098405802718896401374748205977998714235426180828016492077712640001061707094467624959736965443905422476020470858628955960375669689722557147211106424992005133364770199584509968702439389103545472983939015515269232968162826901588422562190808619698193616522638401257674939623991580508095809385850392120723947327348068206664822758100752854122298408020521348848940890028396197836788747456858011654628847715931837512372333695871739749377563115861759296973390312918442930698527111521288886416318583507843600159750492637805202811546343797189339547002839269746421813099035626763095423150703079233143348721204511040905714446241609009303686358859906346926407223108581436535417405468052199877863154844992737385996961410968367545070170148381483709068388964519225313440991492068786847781347935528578330134603673185698712221345799228685834441866757668340674987877143374095312328624703877316232731282802847461502904723831550162057670135087092466442221125343749022677091501226811748804200877520718068908752958557624798031679487482959205547788717468755896988050192713737417871111740397465822948803300546470786022475301761432674312614652816670773046806363000316738929018594745291906722243251176978564990381201704476377716070972712965095740460843265509283748127041197020196746348512126469563874660436610928287097637992838097614707963049726854045370990572784947836563814045945577922311507987167296753293361872922892247938607651159162592477350103745263481359953244088215023128166133570779790186233299368758006940760825687311503187156302831235240750078075588560478247095977304906721626520327433581979840677496762298418749732158618570028383679320537974031781284)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [9817805463238320359483404221978733,3525799527258447132141183703220,25962752060549764244564007510251702,2208736510122649265711853345140,1897361958000005990081339542580131681675717301429880497379568716764979892190386555,233954512812614967934271099628589652375,307103760846306308242839960,421299992171527196877224814130792635338912076933839472110095735196,766340221563228610670968149338571862496248626595862941,2535592586410618531096072559006,309522645683327902709422495,6277790230547464556261084091592352137981378713846871333281,26043881727983313431868122499684773,2535609513881012426525422098854,309522645737393088470423975,22433835009961551108526,309522350427382523064326576,309522645611279106643564977,1531978384009131732987858711690944162744658620024638846477659042288880408003758799573510986167,308310915688428876219193784,25962752079892577376412467714365881,93544401662854730852141122598488039718798536645050,2525669716493504663652464531901,6277844105882276840277518314111760497758036623831071627711,257528946742000473761552832,51428270734498339169747295332506976564474106034144907198568899,10385831803401509659648809564412358,3763492480381300654490329717191,30411742219726971969175637260506007818336410305010797358440855948651628730420622205205611087591830990012246289861824720869837,2337507670653596743769121790414,83086567542025316080125883188442569167,16772076944665936863558944037448405764874738129,31436566948994058131924,28558900509164714169729298610035158,29856974723800044570495393638947287,579274657343784501690655370805927760746330578144090486994442525146,824296065422340786608488625823458705003964668323493836116967263116986729604296801961430446310169059203550,304676020545159097721559519,297428959638095574791592416,11419370051901104164984895299077665612913023459,3763488853161210035821440047588,51428099089011451617514029441513478116724205315751920533346790,37635645818847963879911,128623563455179334977647650591248592668822084557289,3179136414621700494063994935786,25962752060549764262578406019602923,37193103907133142899181,6277865075508081403726635485172563565197241807970172443124,33059303885337755949559,163514516476654276642881347005000980987,257528208872217734170188284,6277649548957036857740061173042238028880916445651621321215]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 188321684215770494588531052864779761951182456285237729318260998281982483627413359637769064466110554603996089647888593969742287622908201225138504026705420961231321462274011802723084495167192603251323978620601392899945619710984385099589659555972023717211861816746529788625842789681639090289245637800882763081311436498354237847665673377648575741417153354240565894894586296522924141975731938769573812684555002938210418117488171163005733573984082273302652631761689852579794871075480188971308814868244661221699208669174102754460982064768427937388797219609688026423496215556920100278504016854983056083685226454730435849515062538882595524319428779393370331844555474159478187869611096245670735999863387954326587884383463417165765839479028216256010174204772072606539816278876471930667769663326195696265049743792986509541991192844376377123792144037730480390486020298403056507679399301116913415942914979663527731260971834448843594114198821894974649237913528831610079326462486553090684825384169236761572267462366306338098531872937501000917917794301373482584579978742560582763927324677025841686412350637028025894391275182602083431537958998783390599297214042251035203320172032917862936080795749881304964969964016675200980618838360950270860820186290604941040576757393165866604959194320075043013210966275825591397026206302997281092531155749484835258398908118461976591122836193318477112988182365779375052565864830646117469084632191663853623114881275398562595888161682054597525251119568443123388001222795654617555265632732364840152215487154402144490865226051519980017319933604100339728391275813231325343160352253427718197374303750917286973462855962028817365712124768787091259993245349616873416818729798489627715288824120242197214534191788457505066706997955468179742624230102595817848188538748485834286269608371835365484123431438507290800548890100889990436387050186283507039802749986544971603162153408471497561841779657803143612370041428688760735833823851239819865932021024163915376162292099073567420688320524567851026002502156353560050530968347581777475168991547897854839329606810227211332067038815655669509104882753692073778031401189932405981673629611372475656688829265529618444851150701477336783280156268697325534415888395474113510866320206205003753237656863847970607968419271396532778409612885814025948018447108609515035525493932212170533641079423601646828570160584684422427222821170216163849037714162726262248038135673317566807650990363556975295160659765370306621962285114584988552548480016163989249689210760673726569832265839963795852744909067605421018252638984069433194249351846956279043499137767538348376958702094604604275090216709784938544857040752322287146990764852844069052761068836625902132278199491221178803485985329594339938810772424349705707606623110955228109727711689744990573095766949844387059481956420638449596858251967842466467028511962746012734601505715885766506541114699499209136162895483016905687347267313798981690810125913980747251492043328660736924228115494034645200560736279118096458823056405407186321014881145497517199134121750299504)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28272990837785143417515828090716858242185514107863291308391530304607033866,22717774497895048345574445624793618,15543241089075864352519911277525126252787952001730170118188731815575709809025043307033,383169562540034442997635304044225006188547660059253304,3763492480381408787072150280763,127330231001709480776382315410440612531545460799290858902876173267848205478802431513893544,1043089252366004066515706783215499954403787907613321874583766434031062102576799294971068717790,22717170333583424789534391629159141,257527913670236370182445800,1043089252366004066515706783215499954403790904057276836055673802714857846124068466740155030289,189005658092564534335634548054537275800351839663276828234275512089053752966435927455111990,18256159462457225882046128684440387,766340952358648759872780403057963606111306191346703187,21156363469654683065140063952454252175241919097317735109105356146973410547263019537594214032337711784950123208194199697398783]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 336749209419227524046390230517552844559102987380598497272456191075628822915357386064889486335387369854909304322161581925357422308079596214226137729165876560467377076795258227772056937444468273671597241325263393352997070002103134479497521071373420148107873396027989233116536149241133401858052044175760658933451994375050737891692108242793911245376688181627349145776513459335704467742399795726894983894155225794766330231300779319109931244191236557843135189654873849934859773215953351470141672838874919938600423958718117871345810718734525142011653171614861381335601358378594247721824868307363866169774699589731190507146260056503556931303189621134275258820013019977952115031114650707547674071641898506611393604317389137367699607427673094336274066305806603813572802941492779024314573206517089365551608851189333380140641918870130254774858082932949376802598437239553985251725843370336501029817776465640247217320135168540087086076146324804238273341548139989423886160265910025181031522595511176313472925113639076598855204973427408302483630946010181657936171007678107520485587433419677055303798478991563148839786452651099938556325969124177650635783329924334477431320098460573071896442068701448564774934237837841749838561755833094915115977200434643846264105273224706914971358147641052481234759602266450483461252747996884459571404292974806349190418434778213805706052502525364859300581568133243482983334969580275366201217391656361247807635505465940995824350142092220004145674257581712956038318611108007637438701496280698057451579016454953258967679327434065661275673501708438586389602864378780337613836659392697437715055259835647434272283919376137382575541160977465266612159386958607134842917211124565572276354429905204541754843904817144454244769834746989747778537677891593889800440043643553551557486074920382889093731644623593480107289545306556456874036659974668570446589841102347972489197591915882876819204793809990523540553828945653384126507326724088405838080496978908702343806541650228945147862915059449624658658630528528266184441338094621941699294572438985110895453230096856316761679456714719964600872500492315004982691659575885934157461445128935518635097996757228711364170299182907523018364280465876232587548359112628626925385059417667873997120399313453877913844641337091388939892631497062021162780740457632053461075382525409617017543061366112870180332920210827766150747370568698371344472017376147048828066047718290281237095340902231218015802860905917492182475242589261318212245887619448022906743697872140415067199852417325682935755469300991606297862599127893745239581567353305789346120357755632710982924395369242571796275471107193703605250298100100715978583783880526230970673451497114919192941568602471088749302272569559925085194641141596550140130674080553066048361329302136001252280783366774322051881037628805328254664760)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5709671416650406949516481134643069220587445259,11062411080211254139453978545289241812091935759,14273696614717812060091803292081320204917283857,11062411084198938126797838748128456822785973270,51227035491445810179175364119167150334846740173128414524251232,5709671416650406830660932685166198241970920547,1393949454383997177607630195066804029463709,696967412583883564673603673563082477542561,24096770406034376672878052190067983,475120244689819433395428624,17282643431280419404746526927559954,102283648275,24015492136224988880823779756383511,85080734143402544896157597950016789784,766317199923775964450375478344296252721173939290479899,3525793483219698919139366247709,11419266602074200829962384305754821824666770723,307093872184388356607843620,6277862064814396362412577200990992168998699843705207954727,307092838319823579690933547,766317199968388345212974127624996169738064829249068332,20122260003954167528436735651093841,307102577948492919201439080,3451281306739426146529024626971578389846108852542400497542074326752619,6277823153064053251238996309113369806182855473790581579117,6277838139667262491258249792966898999928459456407943355759,51427927407586236171477439006484879860775486181596958537129329,37486918606071883734387,4107749086650342773,307089590593983898610048376,307091953200501355758263673,252573441568105699873661650736127024509,16771543448384361954585081760516164900261469566,11419293827322010496609293121531030486684376447,19489294687097344748650933593003639057710054317131416469728164656845605384992342613389,6277838135649961862064007324101185417507227089179852512659,299839283294049413585804692,210377886208054999456685463,287123632921345231827787419304745278874,5068891273818177294783936499331686893342671620826733619056741459959199,290413121686902082249571546770654917872334026447131403579185238372468042669493,9220259513339375257505008021056950475829921145969467727288,6277838139669314388515511767213701570124224852406468189627,15543189203362610174759178189053654327930748253938432814082340109917723367915960311275,2371653599921084453421167483267331602921064923321350644278014627784542689845747199]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 863085675647566344301142949059932330144892586564711850352538488123516093403830634936052285209900546145516616537691694840663663534704970760627746868434018181916107965253480967531380851788682611859598967858989539394752243373269263399598976411302018021529290279583968143800055930777796794463594706449236325658262132221208059664633642664049612329829562897136959287046996819904688479436859545380793987681999514415507463315781217802711618511953120341030833850104897658263607560210820917047269899890201347226403207024789640902832352393193805002660893316041896126149571059064805610582863584166456853656943332184318629931654360513218731811144975256445306962276635993057897377329227285757866582362024756126477106368198524778175853187547499795515620978089897437331995042646558670301230450204916832622540225515942442988792073397680364903033375944467073052486686839622851937090502089464681843256010203688468293807033176768998523300593321211020042211644325913337644218366429266560503511744561766405077450182906773345152853762852746529439756489340479215475389931678945110106036848721560090997511379498893731701775977525696205140997044656225055540459895693436558766955835921231147075824867020612626608584100451873767231284537801005185861537737180501335658432512780487901785240064396935621125183158041777482315637752304992274857094470664868115356990078355085292227419941153269466376435677222659532900986964510484145425149123393513476390057405923976826457592417869459046079051470102880748122657079376794053063020892976232942408918330796494424614303555128356533456734852636528362208858304496628156843382559067009990885666772009347084000196621187888988938324097161396957029441688392623546201308793118010322639231718885359310645800166291746538287341249320326169579841116206039658667973180683601632042560902354199805243695908315864201287011579635388399568572070137420492178571691362309679376677864758776759084704447275834195536767781088970853466323709371775899943554273207927598220245737599404774065739682564101716930700518237784172520725873016635166880315679555103359775917474333160383572511325266789818402990528442553922345940125777046168374401297563103321864561288742342842014932307587502783960687735063061265331733854229351873223718473951478798903264543091976279613855644072697191612769228760800440854920142808156601501890637510111056640762868563305924442515666707441780786274280365581940803615428074126916608366607124712046770437803768369194756837688472512571338111217126800482168722694221172003323443858905394036254890678706978183811748735249487123324353175034170307365556587295681269342967819407947292145051433490408820326240072255045626012299363128690803314890598187001172876959226428941576676051288117944709161899004915633482288466602879342715763067078134907037720259453940973105358295233769660082898229125337820657940567206988208467938153576345257835893624451588747327209723094101757668668155594507676436075074922643123799988229937276228459875221995797553492395595294432)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3486222926243858164775181655600,14136475200579683564557762962677941619094102513156805390927357859388923496,297422760919513692418055825,2525653999425228377071870549955,1339504275108472125648408396882977426874312,20446778552776890976761374972977098,421298987540866718974211128488214765756830866335282382511839027185,618761141823493001854731712252072274041367530698494849308109316083,37783526016212301488117,186766351242962945871931991230641741817,766332913162886909680345280569770263364753578719551482,11419326497752872952185785052675464301916299259,760344775311195743273228227544281352337854185371115517,295009337021345646195941374,459410260377588336681721855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16030085118862285432892857221208677577308844722564911443543263077367315529194337526325974454449688431358293681525940575905918471860801220573432916540550994259767851652458243721609946549530364008065984688068311100936323518937060770828507676895205998163915063617251845248183626910216242171133905932472694933823075493613909146432666258257992621810397415798067080286227460314135733303967807007213615364295763550374254692775375871899668582989387158131190492573217978799297430218640249005931595824645351846589306994722431122873658088096745085082531679194518845893016253538083244168717449674826177256684111925577838364524225328607554390658040677740666833054356425223745640695021159126431955428417780564422450327137593779928596453678255412272858145147387010002629093503155573132942856399676997882620545904178738204374491399018266906892213550005683250926231360790907843490195242523120278414964643645726639556786881978616610262712759536076067788685109016869087069367549883276865711791806524957872670908620134127381805086727726886348256835654172728171557749703786955407999689684533187966238560329287920970428806127750551781197405250757964910692994301868268184819966104384923862277447671552316908135024549716891034343979259287233546008277065288418705802314505494218119409567487437335184071351079008335988831663706436063263551622708878089983549384618414992268710316019253913598729209183706186585154533258579290925757449269557805375211545830534256396660103917427536837333163463673362033339266123618646054375007239491797357132993885358162454830040292031221796404282970271099777438149848971207400485041136585169646441914828132435318167715252677767092487676981692792251837751189025661360872874576501849964969266757518301315128094160821048016419002145449344197681078007598702433293998529324156031090510606107441669908223802698108598719801083056486415247498473015162683953123051020692366930471669221658822545055910546549181316154119129406315928187945982006461803022207378903238408639533306336356109466588556553412170369962751795157201265501296309346749706317918875830275611177647588853909487796288337642502214097471906661590787657360129504381332216868620916997995341801994408378386685596584157959309892192161303955430680408700182461926738760477592981295128498505368454762016677673582780609949872386352715724887524089416108010820388363053663077507251025585456628006660878190577002281046913076185978457413300349025831813307920795577245650721655909902452879479120937876742621407404586790885868344657963083785584984228462866295075599168433559680039348641882594968372421692889023402495052334625607206606186681813166191144235720005442874423699455480929926946641492231378527781001196143954665839337549961552975911984832426305740117171979569143297373883993261037777916477797781997162225431392006946760271764948467156372143677223818355316404184053986906518460887621076588958092332024386453866591386278077259455387011016)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535609512109836822241314643969,309522645521220304209158146,31436512846421143691267,20771683421107681580627747781255173,168829156453515643348520820358786228231,421299992171434409061273949766321719796252585557487556264807276553,421299992171542162653991082576675041071599091671960748859335811082,421299992171506244789752038306557267313150256300469684661159632907,421299992171524203721871560441616154192374673986215216760247721996,37340155633507915407373,305885979562621037255630862,309522645737428272843038735,33208012896797813874705,26714002272551601184786,34831578539479455080467,1238086334215693915647080964116,287751354254497071139168277,308310325320560923475386390,259946208121448173377921047,285340291827831633759871000,425564321925098646422986777,11419293828651887569087803138092011595572387866,10385792179652536075982462998847515,80427462483646074331505243783383097372,10142413177599551355144972179087389,231611567138672606211101018381363730673305334647202209152779384370725084504094,22798626846204369433636498041348127,236623354943004590835308113878462898208,680645826567266807663659079829286663757857,414716969409661609421008138692254716048016929580804027029562236962,309519988901836724865343524,766335834381878704448489426782747017871582339453001769,270825063713431874027036814,93544490827722571057200401869138305252578396315795,3525783811222792113367361429655,6277823153064053262132684591977376172824307101946831806617,4468072241212072094,29856974733472189105285962174603606,2476177510334555939558418129244,308312391463996776758845789,28558900523671824005096063351300446,264781763735840319162917217,421298986363904156182286503346232170187809139513956115947365245416,170160738050725037788675036783287575018,1897361958000005990081339812359218751574448854081165705690005229377562069352784363,1393918213955976144416271665460025921217006,309522350427358332196889075,6277862089297448260306583205083319875300539887515617567223,170161630585714125146778825438753399288,3451287890364716075255452793498939379351463410742755524774095244665339,1524632503734252141104636469217325713498623]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 213226228814129527819544222893660383940259015364161291785635793503547705722730544972631532684289496905738871335951081228706640124141883424148726905665489542499269072576229164990703705641032873424008966576300033812723117725315917046506708471310481612901920548021913603546891736549905079357614786240250422512450942461160166796296368834373670237488329731835815977542066748640221269534852912820582916598121995636029904377720165366001718139803238499774103608150789744954026327006239588463344153491285143351045369645117941507020506093246009069130175096957160975568240644180283157795342403826067496910877795748192886576676920234850770463169213721213872082925942590926277027879692946291048658782643884842495631440250354174988594183221790853085927625220952180996640243734854070968888455326533492335418351292156232326758407939663478809006012090968355788643001135055965467216834018670032908012923696522353539268540854655507951464613750578676435147256393091122787498138693606469839722987572493241875959174764549732429815170581503705766609018090864887012446270677612242867935170314871852146235109450516741572526607380563792763558558263884530176309572168814647006838300832699394757466757409443589786442479390792543060297695588922117213243216835257488649689379709797481307212022148509815404082820281414869597876065971703625814611963120080627239042464914971723172186400627690221653211725871817095785740537271550312788256610869697202787895932409228133520431755477469570093355333464567749848881499565515850763499873801241610949081377526041817616889455740259350292105075433761684556296682514806095611362903781945177628890073210442055479166214604699293711965885047095797904828974402796645729596889595778281943317487874939213861268139909548518896139375301198887046712494939724881935945013790936818353122774374396153947758626923404539660645318791266688227390825558209954414456885644026528494633658895085722621284324892358145671055022586638788240637006181584816120017479859529652325223690064368993547127385053594652400036034398521001465000686323044719506275699512167862707183783615885591107601576097851960127647707419508555868140796486214687021027028372359052962330377969695599138411820651886829765672449160960538498334917709411989501376913177285964240722850783799659719944050365431455545088027812378750663936516125252457772331425007903284543340963549657052834779748713626091893275971374904920474084334166388854891397009107855166060819345145704737052305900626475401194806011382838496741792785716620840834446244379566869870816678831430633851717442099623712300616973660174456951762795538969933430563423515863594310937507489994447142714667555686174017047689159699565175448543483288814379964227570643026593779111387231684684997084246257252248729276018557328891643349313060373952764999261955666505209496286447715691568785194073002028226558020512417704236221643159734725335247870315511509800891021041465500886560761533120141478684214331640899592344895254749803614899393768955657119427463398980826381780868774210884610345630050708693525831378988261463014969248948544106952345271023455742)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3654553748068741149434301129316,696978714916565619242009948898823781753446,51428098921375019065220520428006856712370190877631746682036906,11419370053231062327515542040974247685588361899,20771683421097941411460480946447022,20446778557612594255219891671802544,3723878398533872721526152503986,2525657627235740884918936085171,307100955878227854523048629,147561995675193791893482961208871527101,295005647204103772118819521,252573441568004149662038090118461301445,259947093583189105867465414,222469359995307095705199303,210374344433162057138315976,94231503562,2416730997464690779615702164171,307098446130153936842040012,2525699947904505627032187019981,1881880446822773258033431028430,257528946796050267701945040,2525695110135119783458046681809,183777976041308259002786514,2535592586410618522291388588755,11062476451647332294574838847430262963819160280,421298987663610049412963835982741222280093673285605529561633497821,37634672962157171811039,766335834114264314224613287407804495256275088389808865,2387028896198043255503705383651,19797741476890780271250157168894692,20447154954256502023191889649476326,307093872112330767941444328,696981372398872730349841765408486441132778,11419364617354309746535426624300214626335695596,37192959791947214529262,2535607095586705468465411957487,23041778053987071111786897221493489,287752387272158597237547762,2416744297419774144186211934963,12549966921802807156636538566172214581204243403266662567908970301739195944491392231054845304578805,3723878398533872699523302990582,20771693327044077426245814973637369,170160656792344492368143442945647682298,20528274684314352480884928457843452,167502525319324692124102191981284434687,297423793973223811311674119,168167626293144642125350187736642233096,276877220794718876200477450,11419370053894946020003314335057637298535244629,2436495720228595432262971630494,3451292826877088476667518062683574076768679872736999065453930369426391,766340951466515492132521110819891257749093359470617564,3343434938253510717655969173537801251745860755304565434821726950040549,766335836522973492003972277738276499986349642904708070,51428098921375019065220520427763428144359487472707449304032232,425574947808184233476793321,203122855550841327644320746,270822702007711314342683627,85080734133488142330802451044958643182,2582563900104276380400549805371144457243991794276446413161341533036520059933331194422325412133825125242491931460390265855]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12029647395604929808524473525608331975618249435667917145674521179506959017681980021909980723828416761013953012961383498350444461399233208563769394001509009766295602482609219484510293047251377571695108410007086781930350437457791104598067110893810646836946000548781401864140823193912771644800988879295157274484727864343967707122781779837379575616588104071968464735493014896897470086900085651255229879871373814212431043451301079213732293234032133968722056969056311405079513696167349918105077342874220267423116833772535276534345290155274951880874706416702009179673607346315006315348296495830732740782800161904528693587773411095484552896360979121359965987900321574079249694869770403096263663857816449744682598109732504289018402631327190495875884565710593691311258029270983858996200290061767099501079160815616360140126260213257199849505251357307687056766755078873963568135112431760832589927723422736161797740009896372944701277298360470142590368582079438246112014039683584282475036338525399740367440927472337442298256856238018720994207674408875939903780632384746075997231402892419485020900702689789355039915165744418893552231757929198790264072254897887504224250217610632997927761484273096770257353841571736340385380068016981849992365958173380011190933838522642007574236227839750736696154163378327266191510602635164227505780892300094241275083466299002177915741223071981279197259970956027300941066207041079444054324029312895698738380704485876554979289324605587723068587501393899129023180470530015378770050815038773393911843557173069065799073572813321488843029970384067404831262869257893223507829743104421623453516890126452674872777151332060444083097531883821911560035471846643030449480915034087904854777561237785733531476966910692913425000880224574751311810875515258125303781211599539204629470577293719924774063982463615307079476961204994029167182150364636796184332527838233798917795325111004657764906274172665439353806568931957115844570851884996072205207517085273725116254822992604106968002203517997907945490601686827641742615472835924967661847926845544830256656673906733380696652909748992013245421991103708426617092778750994877444839943047228584366558650627193246399682307873886258530334237511834143167763705352536848121753902718290985990467777946642503866994094262610427790739076443857396960759434727466227937588251323474885135213366314025069737123629202080329888647075034929116385022935433242612965203527900198504696259009543525973942236830353205438797827216223862945916446257503439776381096094696844780816905830660942112644878708151150469004878981585995636780843752831924243420847122850951969576178256898969473793914708875212067718583885608028885412094997284558880161883486912902814806604119875954399441328244840714610910785773013063866920629891319356421645058363664192429611130893696106967597304008368267010128309745964787980026032745292738356463827851014182227960703871405555796973723185438062012733311578276281648577538756424507011018607019819783313077622060037831417769476648160168975129419271836744912921771027008797292312324086595198884250697)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37783526051396674102327,23319422840687685444705,421300393905894589436952888511177178054117850471899962699433288998,164842446180276983570473587088949683510,304674101200849982505526583,159525858289834770615742976080982877497,10705272475329994176198572041897099639516833084,304672625461324089499952456,3451292826878388149621058213427017577799768319618108810160308455646566,93546988865115691499202869614403571644496856589672,11240925972041542569617493912064627142787868014,152214456206952561939174475619861996916,880300621765927558219417712413718958084257192062452063752450919185217280914170695094783837385795477644666,3451292826878388038873579258406488380549844505451618647624956565693851,14419444470850152187899384375356167717731024719416014067131200419265995400569480256299993070249376,1043085769645962127535096038604381453791327723279330834781335599309467665801168746315617412534,70000434652500032925547329455665936535638288242392478083872258399321147459393328755230269251429246421,23071090457142949908223800947655990587082850972641397515227913608331725401125628585441,696981374021465533701562055925855207335397,3723878398533656460770491016678,187009080079239713499494471641960957366287680805934495136512308062252252800825778761836013,212694653870081251430629978591428781550,63286783035083572185062306200995567053423431264001104716575670421756636175746703114549492641705703032794053912063]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 20632745219043286923663028429460229029788856981447869852013380444496610685792245454749622165396617804998159192588255096838021080122066292459195316393380265154799945392468238799194931709685936083052724117331528247989800319333121482603980121598799821970437874807167911083358303076290958800509648498381033261360945524046282673936444496014621469996266334724120510835699812214903677332863826431834070977032813640945515761083442513954364906014604753820915857027770655012556779992688316827405517699838100136256551734920763083579649886167821037701992763138679474110649229967789139178880752459608030286963940559671726885698898553426494993354866678757343433694284569255310637528844720805955781883173084721410592181103504950297566088672309206774678925620656477520489889808426507689838129353333209568222978740597257060206855076385752758368707448645549727693124598957107396925525912290013637332001254416721568529239903861180481955433277138843911257913828577984728393005313345639376592282695252528585680827302464334387660113822411051326539892504124574848981127209603692105971127692609921263817696614482104911937288867022438466194572631844000484709592445177586850223319075724248659205186875176733765449311406846857749226867646251790148412215678905600133062355416456520742774750004311945688397297886784333578059342189607734038233713311346555239553174436810832952416914288379587738492266278625314973766598261436888626837320800853111851616066671237147495446108114422325188807099113285808394799755601348608079423647079783646771757946601390369293614062552959942127429894895000335219157249121246724765724939968815949340403700880786367087143113617439478122170514432498854474474109355710054757460263145697700867076377133474825027123531347574150035543144961261572564814897835771936206051354272706611200041396646430469907520809315378863526628520793077620065621123978931950190679111055353710880215507180838110300261613740679255153468702461142525848103519909502188307199106761962841569040196970478486243499409116850824265926466499928826473369531169623721023967684315862186320941334737874231807945778114998549503964887110490637243056705638342352846085070092078309332429035516208314022491078827422369015007767938389423221429795693661711404141543838643353607349164013366903649844336680090526662528833141172614707650319718326556677070358874409121438634608627861049867406315489812686563941042303960073894602143469911913829374456009583068117326691954352782821702192914454424491755609231573265720098179977598779046730216596422128427802704257456491382428908255937197091288238273506371028940524188120309197983778158841607709828100871910173948754314334987147248229206932862807230969565351982351896328754293554848179735404417561672945931789891529391938657501867207242559877029652580197297222092734522801670250650524730002693091089107784362992702971612893772345325838959559561081952373016979967616320023369083963589488882409873223823239730832086887410207400)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [308310325320554328553399854,37189807122657830151838,421300393906053227401559968067198288621526551436072586135554926312,1393964076622196794038687093702580831626996,28272990844371179114525912069976928761189140723831595206526659612367562549,3343346067748239133673271868925274315955822348260608454241221805385541,8544987157869406806453551891405536856464630282336648923241119384991541584349145345491791485118321,11285538356791663471934024223290819878289680245,19797969280834093634738913020618614,8631865044590599860111704033701527007841442046348542912377,421299992220602993242864070593732693089482594142248913908325525378,318459610712820010437045557280284583303366305306845612659691702330985798051718,127330231038770181036793468764506829626331184541235107708561282033366454755561967035656098,10170359462960471180552221447083918498686871460,8544979008233410646346904031232348486370633699097331177767765541701417183273080150221754746054576,1017791214227927064858658581561290757905919002899261365,696978714916436845672630346131976739399606,81851585437895984625099885882465652540515352881079,11374757677786755202008910901901701267931211712,7356864657108652269365480748969000631875487073963955333059,231612341010568677460634773189060121300314643643372546905101656019427266406354,162184964348592895055781212849294813143,93547479383489460204811809809517979145128948639709,55319334010872518631777532323548375006878170967962792681266553484364452342132039264612228980788718241626991634414,136964036948595090226262069878662841685574701661349030072544652016929415086545233728038556332754351307601489119243793615926360531900725143551]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 51148107763765738876599624820697561632339626155686005551474997172476090187613322506863458187346262195944520253366756107275465159035224081672703411727308924635905677198243278336662800185803268547788360895860445158883400749211720675873337586456566422384538941368313626581362616102769557182084727842350074723096946817751922738695817927100663170759048933183162608420177646989552437767664944240979669304758762423543004658039109560695250208330368330397280690978743519043001917296300248667875234914332717037643572669049109706803071090360065955523421775927882270605776778084077828015721662187374247610085868244559871881710826533551259988776531121614214442092249922893809445669921055790697869934610023644903634911594179187192801908264775542038863457560213536681786267082525077401296210328339846459140086315659042248060726793744270789156735547978914366965145436708040517513332037555611437716871100302020952027648155588579151920990248465959462154496809359096471704571277063467104874580716770006026638127085434407980580386192159735148895333668103703581815841272035429726766481825258817128540468997102612514179986835429947561829510929282434852590634787862438775664678969733490314757423498764971214917877683526373467282161473045631625391301904685415088341985200190405887072533498957866063946231539827699570405358676243908235286027067985631807510613450437780355043195148919243037985473956881249679117912877482239859045598486208698481698045428212262821616254390367856617346808295242847265397737616934329951967733784867088568304141704129740557360762431997553068595698722098750347534285363788587914820743835316104023711822462868015757986907697430196430006685581889046222087563409347543919280905047678279996092689950276025910971718623158103591091194041531750389424241448998156993724337733550554328230735777679981179892507097662106619569645193843347118170078618934056987151763549702519135052629658139132729856457936644324542969637906067938978529012370742946080601932954100187600379876330808130631084776368124360954270293110069447882344592739521512337904017713405486621377782580841564776306539852872343181433887150800396798971258871358164953613816676403849089866099552731941976194407394573369168131163342016535222874648104982218385854673151036771075070544110380486194895612913084945554614128699175334391551717878525253509823742080277723829831296858022196854791250084964597677259894177431127015631946050090708727584661584429164544271862392801811920401490082405475590999544419981308805267539689892504794110942401466009285963243950157692154817774890835761023865056308839318148266504341757573590907430902784690080594337583818145496633623350362253751054519263430731620339713362855282221052648085351622032925812098121953560432534478540566737179402265271352972220503105116136395551843265217056233070820275983778291954354765)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3451292826877088476667518062683565436786707342110743767940533536598427,91354825546755280050629423122611696372156126013903,6277859094314861093572793508822824036202887056216975911376,249915310332780058135959797195766802899,231612340943137546407232491736603179355947172583620426477773081001071899224538,1897368297558578620572284288552517869546645216057540223494878589486469118866401762,4697656368269905458488271866121312463346622285444480131091386699350841349373775826822406370502580147481127423]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8995526267424132509367007047150569764852949561580740272489905643782837951046223637346210622652706995944356489582042283877795790546233165997891910643653522878336707041915257721609495096697684798651584527578056011432170617692659662867501587488603491798724412912079102729301086503946036539453503689542749635903117276351616795068914508723898542865422184592903561289496422662573184225135785519495957748531498217192837455260310984415536956380241059425646138797184025542722271190012819824699024355256715579794024733296061382172938186616748794495358715398030313398994794795461728272256383135867053531169834784378792889905255293762323307187193764108808079303673140499452410980325684909213390733782190904902666650054479874404845504080550439097396682250722638606592491007867923027019207134919884845903160465506546808647672609624179820187058432184992224760596097182772686730099609423536601584682774193229601541318181388455095781938734534659065387218503154434317476641666932211483098113846829450012146626712332612976162700997758195638390175077415043020000468840856221079529307583883766634755857413394621694474623193958130583772482688258108338368018821630898494883845026441832145093385705187313306819749702593044714334180135560512833271111925164820727485478860385151996812347758237758100090486682059166682419412320625200988566260038088818871901243580384062033650759177868601652292876637714977492141641811944918974483729838606268605101542816719326338688302423928858495978189778501297015259074260291698515626812368508509768151441785062911606124067054162795142797604484047920500098443343614555316169486028454132534908053772382735289191867152461014958684681679419871491777838608510073879133026971794134592619405299339162625506086260850507816165687575573784993828621010025445605536069964599015949941534836037362091347792220029155212955248920701938054331063893115591371689810164065781723311150521089734117674508409216929217436772357949949838775809887995278521574042433983587385958869433316127515335768421874122358279010208507592437296648099020852888096878088753699900905482710326362945562529953863146552263790951431528044676327496584725389853356500091077700740652174467762407179713671889183653068467690957953903353755743196734888670970831933064767621377708783507022514717067711146113007367631971392713777488279481079447773663031266499461080502657918709616739834669103293763623946022116186257370774610403942918210560665252123982159602081610347949930968762925488242121131391740644362443916839158969861009337797456429138221177033400845102164047348582728355535641205017482796015646766647385769156295185697404524992161618256345078453843296929580017094770074257487805055105051188967591305066590577119970032303847698004251016578201075832184799847274063413417092582385938791715682663586502112623330148)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11062476451647332393619716496086790153608899184,1065671462589152694146249770620076824240786870096931574,421300393905894589436952888511177178054189177390477195194422700967,11419370055888788310832240591279223797963172779,421300393905894589436952888511177178054117850471899962698359548863,1897368297005980580569852968492929898340717938590310577099025040094180442026978252,51428099077036637282922902484537275842207956954328223641775056,408133343947913770803778182088360531099174585383562835113509432275,231612340943129318884470405635046258731768119626958480920382939393490772995063,1350399957476322504020524118605972898753531,90623807113710236023790926862715766513907148958719]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 470715621038158567918241686428172543146505037086667509514268367916106845586725401444208710649436391879024565000843766872535245966565494595212258410072286770209384377445110698739754964021719387866071123340568323083267145646221975816718421894090337435171401508256169162123932555368997779872831985480527309833919492520474143345121989900929117933665420500526190351455846188702182750030612360059503171260448672772430496999206447642365246865432190497445929526154904653483218340701788596862121714533271773856254936486048896543879926494634374599839275363632429331892925773134091186816055783240004082743737869327131391113347727900428277128613764807062507470293238348227302864703559860585631425911207210213872422434543867162107871423986497790800169951453438928109597633492507954563062912243797306922453843649660981734297655208752294216097107049441048684688060219223279304923051406021777577264385770603608249233155288042360837318299064602470398897258852088971701248259985597235621146230412637414475074312698149030834992837397084613890459375713636772503384272249116122134749962599637276967949352163889158494314356875952037615702974678567942356780049139004075057627582915808027770418413034351981769242023285652822235478707827248279653969652951252314969649337009255229894108102148044446750462165883210406322734337208765293007161955068931304128889750131304645202817686828661418234307441618209351472890039034882787276310927006644887610107802949884128466279250256835020679709286293623855048700822961638060613069413094775758544306839553678022616940153407625771970485254903283817592465787156841676692596744028043328579743932812274775143973572120933297923151149592248378692314449312114232828089853206418475597692629958225504006650597803072810329042233133676499832148013995914577518886696363972642025347850635646991889595808546715549971265462631324388940551040894454587617127513908283318619770137290520043833185186527872392084703752138212807846449158374026888950703716522935086205051782218987083513264059657569581497088532930691758291446727329114441371669646533963273204003138414728137692422041115897104854521160696221575585053014393270285159213659992738072940139184722330502061787259669453950419934977725565759208929225229851044770375639780698745822021323306542477783139304623307443672089617704464430561626114656705172263931407328716600887664804153301856487908128229030996838581630905059170012654945639611611852846352361838048974852089953614298704849797309519668435503765208360999396524506758128002937009695016163251586703827936662061521702139388461474829891680156418321280998474993213945839206382681523624598922188641305126218345439718190517063817097073954868728070570918041313272440757423913273062931107904650057180259429669005638341533026484564308569190306935868820114464003306508560803450667316739700354254004307235621880900384986668614526572915425614938789360)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51428270740465648124628038148337057867934307918933100914978200,167502849718975651041052301888836251035,1611746120192013065076491837621997260287394,421299992171506244789752038306555888069577949888222245339419028899,212686865038518680231740483573186866602,51428098921375019065220511123167457583457161847284049051037099,421299992171527196877224814130791256095339770521592032788355132844,421299992171542162653991082576673661828026785259713309537595207089,307085753671212168977493430,421299992171383524689384003016666408776112472302440095820383432119,299844891680778949315308986,766340586670952767794118538834797514539396439461440955,5284570845747889303910917243466632383720933435887301173933003764575676,5298050819081464623808250751010142199382310180673958597584025061076414,5298050819081464623808250751010142200923931787428253011927899216719295,1897361958000046433298175857866378572850833477237541033104287363486142950990294465,231611567138677543127218732649704638654993456637612308767883625203483808804290,169105443568487394713211543026546727022390392905282842002264600558322553019464722357038532,43291204368366709177638234058478652500071094268524633936360144694993137093,1897361958000046433298175857866378937646309091285152199962217226449038308054183366,1897361958000046433298175857866382957668043028970010625615699928079111661875539399,51428197180679686561962836946138251875284787185856831340588499,25680894312502955257301,766335834114264314225100094965780105705517483915324887,30830530399284500837718460707810776,289508496070648292334153002932355052217540736037996631811950707835836453268959,766335834114264314225100094948853078195576419999657440,421298986952388431281709806867310501142476595646441183899861036516,187009080079239713830805303959832277331865002587372377271488757253027497710633852221566438,2535609512109944928430023749095,20771643699415497319140259325128172,2582555271896008138667948532213404264943934362791257529387401146351710041425137622482117563869102173576658265272358678015]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 34575700432119211237734270430542124134991149554050896362706080344640939207685003254777987450637289520881837433861506045235291779593194933538191037610929845034666363382857343502179358469262566001933030492996564473363413176664245031884363615409481421637284764788385937239321110071627661544105343573563666652399625421281100721096347323194065600767125272753195543720907283634089205937975472076369711214827407960457405861769300348175128484273926487204404926491846777405736097589500545578644883303888210024129474844549691333990647663045715545866475192632483737435465037634874804962962397322516710579602229311293355345649691456573932999621038023647604509703357981977010599614269248669331710141222205676825467596877447619509566771242241824371355743701950380282982309801057792244359007993594341209063435132249401596893500029987569759747337826310604098598666186739491908078318973543283904628209369754920564036449613927003345660985338677899360279851293085769507858515510800960187252419778909924149899449310003394281827985986537024322124768554301497218746426284988550476313628722786361022963193316641819945921472371142407842156653031877982728244735914349538558044842971551998601444070106237508618525094001166396246075054637055470576083920834549077316695851610003807988369503786309951569205255978899373526772034599991585362483833680535142263771550931241657517987928738706502373308478234584467080205395992278282040173304947723995785868874716401147270573543552391808853526182987325861707071210764743049996921858915273213636411059746212828277120462105729022910001065308383989179658387410510411160016040393463143304891134585886141830989116379691386755633938959226804983544521365176171294970151862615049495555572220967018507350525590033962992050325698423862519953009395745342206652322331294105612545804328849524176484571055652874250107824282036316693823881778486758170216326289797375211729598749661560567648475583334548008191563270203588772084369580143457428933752522706003817582718201732858286464757759096662855893818179528757076908089909978200267004498737792912472571379470057487879438713093233570043463712497014479125140581293883182917113401428913040189752718464278161616014849144531888824520128633640403240704245185577404083781285919479891659260061428430018732157615257158017613665013960303746847620490279760075278642363625182419861299385183843683877489144016069004504303128584164946626703748125197501214219649465577249298202605491549981004975174303775040084717557605801346946129056336789300535877032171023123876498633245357222981613278011642576731785898500498972233076419743656835489752285563994620142604276683658241318781704968909501962077527659452915291139294569814298107472414695101372167534643571106722728909172747911868572710176176489884888792521003253840058230110217644378998412306302414526064182767497969829548156855751206842870426286447519718473039484689058275937091227193277846299381347397426907817296862088907242834216742212327252633960372847311280143292229859256328407760647664979888)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11330128960803081539941689433926905236168912487,3451291182378338757550083373238454167412614172308120449128628172533374,25962752021863400093065534578929279,93547434879989086216542637786606765842461995413125,7258659231066220084366229783599062478382191253577351868179,15543233682906386091378454121308759923115908917666200752692187672735335292264625647385,3451291181372531155461475907610932385160085339255237043570353919405859,127330170293307500697236216317501498250357345400434670689743107706057430855873853098209098,24339891873029890508270741239017292,421299791304127992315599560264758726151862577662582873067187253072,291380788206617160766238547,1897361958000046433298175857866378937646412545765489523399492219435515277387902810,212686865157380271538707378892490714971,28272896379233098526271819046708282696190755623512687431125619517934055280,299846663649194882280238967,421298987393824974205749159343784759410732710817316055490057121660,421298986363904156182286481572148371235127612918904568707709579147,51428099097976300385953521223192952778193571910686999510429582,3451291182378338634829983005203155637626572028258691396372523733921679,51428098996204633781196780836143110393714935681039437640150941,421298987810585934166607567549979003136214398357711591892589653926,231611567934086481799493799835965506201163986568998479778380222167309951610800,3451281306939116439498606486800077350918062673507121358822628446351287,15543233680192287335106847291259295211192602593267206454162042757164429864654666117050,28272896476318269216299820592082354124325084192821941404257454056490840033,3451281305533781302510229081016957435397627535599383328545504261746659,3451289535869273543137799494032220030208515667019749222444164637962214,28272896476325500486547823553822565279137908431324995940007706310451572733,418006572159386893770446476515731063946852590148795877977702051839]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3538656750500486135174131586284620082643023865135124810908134706323321666185027015807576293800733494704005563249662587276151940930189331181300930023105718588682034633890602585114603225180475021950333902384744652246092937201081660470213204517539568001681305660669347459302371166534448426264538319735095874379502253016545111519917010568414989744863698104999748219912874316297154491203838750363964116110536298818180328144840355414888130284133573817852022066873550031376410921935532982234853977663399729485565332003105419523201347321169931186976082902808062204060373900460928118323958356862513699494961547067797805854866945264641464941986790600793650081019088389078280581424775839660275669113301726642854319575111754747569566977292672608341128939329990577471031582163165699181086199248416123367311779084635990429255080623144251595390978996496418076131287417867535463492187342811547682536864994871640630462955557059551079904191343277989466834745516415970721933566491504410901104366640345545191843386352443927457461358981180827366097129135235008821278411817814983283368852584749770600686543459333274672151538054888916471536965033510971186348632591985485201087506164805517903939915932735628141830109632305153524117246172835626472725158655138019576396445487807026047384661644417574059453142263866619049854867032291670311109224542937942309913686035811804122387338660779189102851797005438783919722282181069249218727412734779219268258682544133551070679250815638217859639338082176647052761042388517689640642633143273848416592397304061091315416396485644014121031059493787579488472271025147675395039407075652073662212448184208942543540021597779877691844568643798990260411257612825889517226589369064971433711730549167480450543344315469126303422509655176894044050501428998016152676801643404154548605132330671693166226034460710356400683735349475481520183090667653587580677201048159797619365782290014902826771388253272824196207177087185759806113011028309711417224743851741602713911114752111871255343628215601550489995933338782637747918618132626832781569142182855546972658690255015376805041320525883756125632758163738615107769419722047448361968463725039819515501738276280094289271415718132912415270176963524114891024851608163364851943503397357544133830703435973968431944781759711476694509789942053898353118173357090939704236425373866490299555565716781091672619116806483179005258449013523159260090273553573910707071726702088407142067349296900255664734769125273876420909866431084521917218768122054084940824600331333481066570963037216047987186053833637004543482563353451699476704998568127295955690748697522781888698749228475183709490722409353788539120703578995016699807497241992232445620747088279932663047308827985540509782217831740812215418648741548816702780550380447942025517455154678436434004618873731228148150479998535981078764980206213169013935272708640390239481962841221175441837207497008833825662606612432848863931193685874094127988639672082590424121872)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421298987491916662904080698366327811938186943075695400365132263460,6277844106613161506984925430786143035124406878781345378347,3451281304730483958801464989548705640578739064414610082436718137356347,421300193038639057063168445755281811442586952983511745121424945357,37193104124863022018767,231612340997088706738333775212585811425378948261809117427766638892506992652516,51428098921375019065220510458553459690999225395380515152769256,3451281303725755326354135686290335656023056459538933619464225791324393,231612340943147421844836365789418397153572620059821503160550908366679278792942,28272990837784540938363843304314868889944257861403893300549839079475163377,28272990837785747049140385146549700534086451654835887444602418844211785972,28272990837786952350753294004673243940589917264407566848447059758588801274,421300393905894589436952888500543354087915895036344811858053476627,1742361373154773881506044735871569185517917,421300393906002343760554655351196811056176067619553112564056371626,421300393905894589436952888500543354087896552223230977791258177973,421300393905894589436952888500543354087935237849458645924848775647,11630833818170527183126617684873679955401015958456850472790734700446225220356641261171385089912779595416699975636831531775574816836202990,231612340943149067349344641150745921621148998952725616501711291703383246680575]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 6762990173495353334666702551744865979194191791175170884020236093153077440046622182990537416551732657199310563405572203186858788960873424701523242616592585212006003943714978869891812430023298379607401094727003839697041127663287660758328917384339718461480798391807941855808904151810764436944223450169475201669405536875144478064910530916990042649035922122624827663024725980240978830596619750931229669905192719400589476535003385694500906519857101186931147066406524453392110318821301373922721808477366567764599370318687836839389219243200573303810678236595120938297979777924806262007995074918164674381899055724775043169519019408521508965132427112680233748628858869235903750677144747830134807482700078917013776757180066390116734063121283747346940542567093418188661438034850555557719321831258834459620538984029082407646340910448345822289745095612138275595843758285296999455106703629672145238721147213052344217922290364293744874555595895579553500925530646195626527834988404240678435496849709448403386579603420277303253691475986279414903236494443193689958118565918570524819819291551143677220963606608493770991375704047955414833566412850740377134139996596397571508046701772969257793614686064261794851174690522464019892779535314615370185103619460512033461697472481037764211322198868672552541691040487519467314659535400180371888719708823201423473590735492361606215751424666792626006841147099318489172326449699890210269416781514191581969332979627780124965262349405548523382515866963818360482092257517206680594154286798761867858914180009429016546580760043019263342371324706802364088449283267891592462001676706855206316993017946885797023398375434676934031270400004031117853555050852292339407517271193017682942651442696916270391004543576824849461414598762976007040829718221759918130219124098878264218999102218529755287332856255093184760063257646297077783073290436570087465064353847380028315373944767941747657699530202335030347095184637165813214338603192345842834418318435848558218232869092238061470048280990720997776756170977195553348833522834041189703760517085548065731216410593365988349834747965653587576194525650898184393365480645838102739127719523527136441715465556851770342545642748372571478784121926547436145398978449883497547682214775501473655102142968318918480864867148978015016554758469245426203599935649701471942684216556031954875462829153030163177863292313335253315289792138866169015839455394154255892136383213553165269213699782591780907655823000681905133184949347597130379230165496793813590276617498458987212555048371311296814059150438199112829870514797840457440700178959202237935425525441374800446991303098008342704689995192557586621891066643913362956481981710292998242332877498778580039797130900516024195960829481258299993487775866575520546757829329065497995031458586510559647335673551617386292422668356442711143188787637867012028650588518138764275411963271183226373213522830291588494478638045657782986757165926515884208975659207704206405326877032388797441022375531779173146688640141504740356034365462818713590120686539251062437764353723608216167178177008)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [766338391920551941770620780125261600967334824070001220]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 69 s17 12800 (Replay.Compact.unpack 69 12800 130322610567739542683432451893200003877438435723990612382781997673086396151297398327023537653427740192445277956862474571273765569049796030564368060976714410902744508063206932762179725817561860953189046687389885336164414226071168396402240096571443324285497656243001897753280551995849283892782681281139149278002951392264198317911911877890206646958851417211325876717268)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461812450032697460891159684080334112287969300230153569807892480 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12868
  rw [show get s18 12868 = 116244402085899461812450032697460891159684080334112287969300230153569807892480 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have bit12 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461812450032697460891159684080334112287969300230153569807892480 : Nat).testBit i → i=29 ∨ i=56 ∨ i=59 ∨ i=63 ∨ i=65 ∨ i=152 ∨ i=156 ∨ i=181 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461812450032697460891159684080334112287969300230153569807892480 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461812450032697460891159684080334112287969300230153569807892480 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461812450032697460891159684080334112287969300230153569807892480 : Nat).testBit i.val → i.val=29 ∨ i.val=56 ∨ i.val=59 ∨ i.val=63 ∨ i.val=65 ∨ i.val=152 ∨ i.val=156 ∨ i.val=181 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
