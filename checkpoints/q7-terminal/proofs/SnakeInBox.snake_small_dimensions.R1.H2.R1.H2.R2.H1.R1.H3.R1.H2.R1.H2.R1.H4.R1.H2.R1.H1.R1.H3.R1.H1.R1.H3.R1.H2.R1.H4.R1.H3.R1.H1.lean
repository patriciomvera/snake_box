import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 79791760605869319544422404))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (leaf 41232558546947)))) (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42334217707533) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112710479093893)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723237347941498886)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 114910844559501) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 29138736029701))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 7822230218758660702340) (leaf 1237015)))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 31338296188949)) (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307817394327) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119307817394313))) (.fork (.fork (leaf 119309428007049) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (leaf 120407194837147))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 18143888236565))) (.fork (.fork (leaf 15944730714125) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280076) (leaf 121506572181645)))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550765582) (leaf 122606352326807))) (.fork (.fork (leaf 122608365609119) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53328528793617))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (leaf 88521357631633)))) (.fork (.fork (.fork (leaf 123705863954589) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 91820295217283) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083)))) (.fork (.fork (.fork (leaf 55528357404707) (leaf 55528894275619)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414891845003001860) (leaf 99517145063587))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905424130211) (.fork (leaf 99517413499043) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 100616656707747) (leaf 127004935774371)) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875364007) (leaf 128104447402149))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128104984289445) (leaf 128104447385737)))) (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 6862972516324592599178)) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 59926403964965) (leaf 59926672416805))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943849737030778894) (leaf 131403519221927)))) (.fork (.fork (.fork (leaf 131404458762415) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 62125695688749))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62126769446929) (leaf 97318524526761)))) (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 8855301943827497320592) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878437923))))) (.fork (.fork (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 1482805)))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953542169)) (.fork (leaf 94300641405253634983526424) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 1564735))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 35738356146207))) (.fork (.fork (leaf 34638576082975) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751483038)) (.fork (leaf 70922862534689) (leaf 70922862469153))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 55531042086981) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 6912925767) (leaf 5839052807))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 57729259987013) (leaf 57729796874311))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 51132727140427) (leaf 44535388921869))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (leaf 123709085556881)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (leaf 1744981))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133264076821) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287332377))) (.fork (.fork (leaf 53332287234073) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725718556749)) (.fork (leaf 105180088500219139439820828) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 53332690001951))) (.fork (.fork (leaf 140202833862875) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 1843297)) (.fork (leaf 53332690051153) (leaf 53332555800657)))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025179345))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746396616225063072) (.fork (leaf 1859683) (leaf 63229100073059))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115)))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 125909316706469) (leaf 128108474179749))))) (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454243941) (.fork (leaf 62129454227529) (leaf 108807751456828358694338600))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 1925227) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 139104127639781))))) (.fork (.fork (.fork (.fork (leaf 139104127639725) (leaf 132507057823949)) (.fork (leaf 139104396091597) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 62129856929839) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (leaf 132507192058031))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 131407411994799))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))) (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 1974385)) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 132507192107185) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679219)))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 140204444672243))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 136905775456473)) (.fork (leaf 136905641238745) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 67627683504187)))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (leaf 114852675792889672658419804))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926084087873) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3326211))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3227913) (leaf 3178765)) (.fork (leaf 3195149) (leaf 3211535))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3195157) (leaf 3277077))))) (.fork (.fork (.fork (leaf 3227927) (.fork (leaf 3375385) (leaf 3408153))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3244315) (leaf 3277083)))) (.fork (.fork (.fork (leaf 3391773) (leaf 3359007)) (.fork (leaf 3490079) (leaf 3178789))) (.fork (.fork (leaf 3162407) (leaf 3211559)) (.fork (leaf 3309863) (leaf 3375405))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3440943)))) (.fork (.fork (.fork (leaf 3457327) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3359031)) (.fork (leaf 3178809) (leaf 3211577))))) (.fork (.fork (.fork (leaf 3309881) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3342661))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3211601)))) (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3424599) (leaf 3359067))) (.fork (.fork (leaf 3178845) (leaf 3318163)) (.fork (leaf 3408225) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3342697) (leaf 3359083)))) (.fork (.fork (.fork (leaf 3457387) (leaf 3211631)) (.fork (leaf 3342703) (leaf 3408241))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3252619))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3383707) (leaf 67))) (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (leaf 9663807495))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511)))) (.fork (.fork (.fork (leaf 12080701492) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772)))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 1138767)))) (.fork (.fork (.fork (leaf 1695883) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16643981323) (leaf 16644137080))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664323600) (leaf 13892714512))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 86871619387416) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 105563719991326))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 98967723868206)) (.fork (leaf 105564793733166) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 105565196386356) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956)))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16643981391))) (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 136354475212896)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [5, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [27, 15, 63] (by decide)),(m.upC 31 0 [23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 63] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 2 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 17 0 (by decide))⟩⟩,⟨⟨(m.bitC 18 0 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 27 4 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 51 5 (by decide)),(m.bitC 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81366276542478,46182978195471,81367350284304,151736094461969,81369497767954,327691245096979,362875617185812,433244361363477,362876690927638,362878838411287,59379265671195,85771840229404,94567933251613,367281180872734,19596021791,27651706912,23354118177,27649085474,57720213540,62015180837,53959954470,62015639591,62013018152,230917039886378,230919187501099,230921334984748,230917037920301,477242008440878,442056560644144,477244156055601,512430675628082,512426378563635,398961164933269543421546549,63089053750,55033827383,63089512504,63086891065,34536232497912903700539,204530908565564,178141553659965,169343313154110,239718501879871,204529832726592,486040249208897,459650894303298,486039175204931,521223547293764,521227842523205,21745864775,25503961161,29798928459,21206896717,56109797455,59867893841,64162861139,55570829397,477245766996054,490440443531351,477245765029976,490439906529369,490439904563290,208932176760923,204533591281756,490441517404253,486042933760094,490440980271199,490440978436192,34536448719079703908449,244119770468450,244119231500387,525629111111780,512434432610405,525628574109798,543222907768935,525628572143720,239722258862185,244120305373290,525630184984683,521231601340524,521231599505517,525629647851630,525629646016623,31947657328,33021399153,31410196594,31408623731,33020809333,33020285046,33019236471,26576785528,22281818233,66311590010,67385331835,65774129276,65773604989,65772556414,67385397375,66311000192,66310475905,67384217731,67383169156,60941766789,60940718214,56645750919,302267762492004626020765832,274909317206153,274909316681866,274909315633291,257312834621580,257308539654285,556419732115598,547622564827279,547622564302992,547622563254417,556418657849490,556418657325203,556418656276628,538822176313493,538822175264918,538817880297623,560817778692248,547623101763737,547623101239450,547623100190875,560817241297052,560817240772765,560817239724190,543220758712479,543216463745184,274910928015521,274910927491234,274910926442659,270508584964260,270504289996965,560818852565158,556420268658855,556420268134568,560818315169961,560818314645674,218839483159155665702949037,379611858025047785011482799,295012731564574974149791921,2416686261896018120986900336818,25962752021863400147132925538177203,164844231180928110042057451347925373115,309522645737434884140306620,295005647204103767823323327,3367337155829698736959615799488,311907879299243541086212290,23909610725211147210947,2416152773,4026765511,6174249160,10469216457,36780085451,38390698189,40538181839,44833149137,3490025683,4026896597,7248122071,11543089369,37853958363,38390829277,41612054751,45907022049,129756600832226,116561923903715,116561923379428,129756063437029,129756062912742,402469848453351,398071264547048,398071264022761,402469311058154,402469310533867,391704363136410020340699372,33650536567599693697261,33945864629959086248175,191337842970864,472847183614193,481643276636402,468448598135027,472846644646132,235322603573493,508035851194614,516831944216823,503637265715448,508035312226553,25962752060549764190503219527389435,25962752079892577376412472009822460,25962752060549764262585005237047550,25962752079897299832976133247766784,110874169601,86178107650,26714110299565811962116,379619974628471217820340486,257527913381994995692802312,2079954478262363281442927644937,104431063306,111947714827,86177911053,111947911438,3050432971794649084212494340367,114094936336,29856974723800339790458176694391057,25070326037989090763931326180462868,473913975381508598435877141,494455678061052546466844951,2297839181240535331792960917784,24339961177120204072243441976840474,23041778044314926414897535674814748,22068380863841420033864592079065373,295012731600610359648588063,2139382855178826834701491671328,113021456673,82956423458,116243075363,301056917940763964056211749,2416744296976998214624686018855,2060145021258005580073207730472,291385511383846930658562346,36750364204313750999340,278084965896596592349352238,33650536567599694778671,3060342529211794655077981491504,102284235058,110874038579,2436495720376259463441191375156,297423793991242605182685493,308311653576219430940381495,28042366043830084112697,229723062631056051436032314,30550979072081988686143,102284431680,3773395991840173693419877044545,696981374102783336584288512231770890441026,3119763651097492908273139454275,696979375635865440794415236090395668844868,83086161844304760700203810415336296775,478750269027835068952154440,484784271504135513069195594,1176138162766888997800771006289238808531278,37783490022612003590481,295004909280271238586569044,301050571450086497807700309,308304126367774272855937366,2525627403204806843238224007511,113022505304,27747218134252147839322,2535609513438380717716632736091,37783417958417406103901,309521760131528172886528350,308303240906006947791933797,2466236504464184582819367489895,470287788290532664729211241,20771653705709708188292620749050220,8600633083084023788327799076557166,3644777174263631533926868586863,470277161668759962972721520,67797605706495997883648211980384342388,301058836672367999631790453,309522645683378482124132726,301055294375075096216506745,3119739471842978618173023195516,664302963572076130396118206641637491347837,2535602259293131225968621687166,309522645683402684265075072,27009186215327559356801,170161387157184808187556202357419348364,37192869928888724754830,301056475002715806500065680,309522645665357482517565842,227301223792641394119971223,3050424501049752422387882791320,37783526058004213338522,111950074267,102284038556,3773381483992414502928971338141,309522645737421677652578720,2535602259293131203978389131681,193449531919818659144962466,114095002019,299846219936483630902153637,308303240906033340366393767,2357267556681259363553881133480,1881880445346907620353327534505,309522645665377284733538731,2079960525695456527984223687084,165507466301828424719526007485348647343,1733320387077744279796490441137,297430878405763610013012402,3050428136091370625695795515827,2466237713242430244858865783220,2535609513438380695724521132470,25962752021863400147132925269676471,2436495720376259463441191571898,2466273982050450724810612576699,308303240906033336071000508,2535609513438380711117683921341,309522645683349892941975998,309521760131528172617109952,295011697718145550341771713,23762234693481031799238,26043228021892487421968038046601677,2495908377567178661045159596495,37192671561568915329489,3763492480381408740881655828946,3050406367162458202950262493652,309522645611314291016176085,304685908918637764114682327,25475914766627096899847910121705944,30830530399284500837764638853992922,28558900509164714133691707377095131,37783526084399740719580,309521759861312195243839965,16877015031739133515244394089550302,309521759915355386745229791,301058836456188620449812961,250274653576205597506572772,24989077542822864908519858592584165,3773395991840173693417729036774,70456386216624323759461067773664432618,309521760131547963826409963,111946928620,372358007887384040822149614,43204940494870398008804077117526118896,2535602259293131199580342620657,115170382322,2436495720376259463445487063542,37783526090985535410679,59818018515166774244110451217749119483,116242420220,3773371812585659403319759999486,3050424506805154581182138683903]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 736906107916783145388227852414926827801987064746710428109641833449408895623873307171520713483051950882501719653135757117214531396139069004358232308680987313473050415518329069103345049800471835700505467846599985355090365167518031008512004042352045845907260360958580465968847439853238675195626288049230703542566849023827575473715944684121812464561193891649983733656782209416037765962045951513162066332337092109286077827905807780401506453414591600042394936484175787801287736541478651861870339023475616137559313332517437149851932654716583526661095568709897103041229476089131600227462670742208068247250961774465211914709114239295681178718677820789280414467529603567452710490446529567822831935967064151852469733233251369095561756203255429793702831993445078156461702517009501201557431494545988879362328100248172203879014178394885102841176438937695851073229223823503703562320797230646553815279923853915379572029617505851804614711609188682269830585212119724044462216674238534324650992458572492752267175804224505630278559845034066238414435095605486261092812956667634398232545860335191016403912306401250102134700941278938958117435844666515756197492009110931017165710717020742905445323286336301861691976499549789320040700995014023614838439756379687625164715245714759156202731523610306223080201098797261502846548598245426618188725976153340749438249443134304400471275641151700497685706154609807559457184124641933317483356369399001843633880532517190680017765026002369139021851425688786112304914267660309043321549139002093505412208524627573356363953411844555648993864545333595612830771270572158051679885136312207151612125067302309071354948464945129335688638580968760695144376620970422760957077789070218799058741443454179982384659881620474446068401946611849670135321623257460274718149631670400603963699465272350758279289862677451602326101765275180371057765137836495446428755332230656313555625655509801354869762348641278542230786941720538603019073602261204762381909053704596859229643624193254859948773019079624575181366392379964359636727095607199035877818058286066288233537705368916797730825177535106903366423388855946288462357292419872526383788710875750660020209343751024970761892941025064950542900472189089515557775209710842013169590468278354600230098252690898573886932273124119215602016282162195260986950316748526775132797098621484536516724352785197499385823557007346512585141356893199056697547968112502347312262795864763664583950707165417655389721179076074458195391643826890681866903154900291106565414380321275803032062620619860603154336588166022315018661556552387149029241085987686080815954048911107138098147259808070584695150017320456171316256125444226643218329617317383904510230883387282952879801962907484124147761644862349145701424183280093155444313767305415907437144763539697905261690989539985403801121487759693841048181187968764679322583554475519444566289755827608658316896674048240067032355989244345347161093366432263410465439779594510422975926550330262272956976572572102459743173400332241233138115962432640046719711552629252251778445911852909641014153305877228944506461358883652993754831441096192528779337199151084089836220608195685363211183297152316522039623060807408498174640497099234475947293378593599371123524457402992936519209190889395683065319162815517939630560590754462306896788588859313512629054864166173851996267301910286825002173036050816681506005560522072573485537879845338866711407504324205594302351069091956075716486286567674990210916301228072205382328148122811922263580363154268932852057971016657988044407014118555923068566290554324334551925349274520027834584990643040485655248303825256805863947558072598404337420103603274053679800937854247807672219524679976146874571127825319049947964467320887371763630728535745816110035703688094092990932186511213081085980772158594079659751398400380457955148890882057267345344229802380816576185853421146473420375795229222475695087428346997605959440006909526228215441750774880758132759370489059361587803188990320792885130051937520309420655871662353895777760904331688896602806887633018876692922127008343105671591064239073727798270839471033244088254186860782494631982806641051984867920934906829587347581424171251973809255615389261961621920886943189603672337861216464838653234722712039406924322198288126213487591426)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1938453072505124126963317885601132298506752,479948568225676996370371074,297423793991242607867564554,110873776652,86177714701,696975387951878086046353748768250269405712,3060266366442401038075685769745,631607277945756658586032111525664624611858,115168023059,3773381483992360453135567294996,3119741889989765757008772010521,301058836672297609680687642,24502240263406274219370601326875163,4248764971648702732978275488284,114097164830,2535607095586705468456820970023,227305210955793596409877032,276871759909884336914338346,116242879020,309522350535497500080345645,2436495720376259463445486866990,115169989167,680641837828544599656069614922436250604080,696981374102783336583550534367036677165617,28558900509164714133691707108659762,3060318349957280364977865232947,631635856185396853927771860908292044886580,2535607095586705459660727423541,301050571432061101766021695,25962752060549764298615999131783744,696979375635865440794415236090395400508034,2060125676673734074760981287601,3169340499331282296842927215299,3109780340941191465814249509573,25962752021863695313034906650448582,3763492480381300654490599133895,111947453147,86177649372,3763492480381408776077034001139,36749337333016075899638,305885979580639835958940408,114094019321,309522350517430315079471866,305894981663805400258056955,113020539644,86176994045,110873252606,251477971261320859529286399,241814238730091270764696320,2268127411667032521142139196162,1822468994867658184605565195011,372366714822651027402134277,372367305118461386107785990,2466199027616526871086307971848,309522350535497500080345867,766323411707186150638722101729963913495834989486838540,231611346997318608388455587757340822739236220480869987349627263581820615561999,34831632655246777520913,25475944477188039748974511996179218,3050424501049698372594478256916,3451282950034173949637114965077290932718672352792506048050978312590103,111949288216,2466271563903663596975080739609,696981374102783355927101626065837685216027,252695751842387430690394909,680645824944624516937202231289189549871910,32470161148251430589225,99063206698,3179184780067605682467221541675,696973397761173752458366480077895551161132,29856974723800339718409370964759341,3654553748068777187027413111598,37192743583977506771760,5709671402691565407028321741493552573827748660,277154422952952319776017004200585204537,114096771898,2436495720376259463439580762939,23909826915584906826557,28337117550869238256447,33649779844097590301507,36601258895891119215429,20284846164662158320711406885868360,23909718829193849738058,696981373615926245292694270235690526577483,34684040540910610682701,33059484033738884518735,32321614270791040504657,30830530399283615339889356766090067,696970071039894946381681397786508253991764,25962752079892577412450068075025237,2436488466673677744489534002006,37191554706249824998232,32026394321216353145690,25962752021863695313034906650317659,37486702611429177889629,30830530399283172113628429471355742,459410703171527897864082272,25962752021863695313052498836493155,26043881718313825678707287722988391,3451282950234845045740257871068444702897812676491381616679231121953640,3451291179766843771252462288583748830437070053866496468333882254988138,3451268136475298053580233448916140184122558649523698253701511090967403,3451291179766843771238577844595915093589493806471447562733946129519468,3451268142502051407205723206461188655453020548507573322241836064346989,421299188677877386597106528909379965477277338556944406097121678190,421295371390864625918012799536203424880733099374139915451195888495,3451241811214865812642120856263573668662905057240793053926230488159088,3451282950837741117332104971359661286847403913824669342070439117493105,3451291176552575315979688411343734473544635031893056963388796283818866,3451251683036883541189982312011352778974091155623603114460969390478195,231611678119347365397524103691086261571859236234442148846086954954107926254452,28272909951363928235203682702877451298462978703419483441944835566928827253,421297581396596030627817434323488626284529200490092634833031697272,3451282950234845108597982014116931523109108541112640797235082704622458,3763492480381408751883483222908,2228553225847157128276899795837,20203716526246517828588604154876798,32174472690159508329343,34535655966783267246976,27451890065298370401153,34535655962384952005506,309522645737445879256585091,36750039967126250623876,340930363327552033328272261,442485446296811935570006918,336094070185619924984599431,319167042423477278177629064,324003335781555780356019081,355439244482730615270085514,2505817944724565500779637281676,406213243949297436000261005,295005647186089374683272078,297422908529495076428682127,308303240906033340366492560,279289906697023172663088017,30830530399284500783604893213954962,493257378863210619048629139,4090301392622498481251604566933,4090301394983969988251246465943,4209143638755366494641562391449,115167761306,115168220059,113023030172,4169524719433412293938318611358,105503953823,105504215968,475112864947218479671546786,475123491568991181428036516,106577564581,106578023334,489619974782594029768020904,421296174957978442649980472208889729993777686617677018249809007529,421296174957978442649980472208889729914549524103412680656265057194,421296174957978442649980472208889729775900239703450089867563144107,421296174957978442649980472208890216791415214886333277382225859500,421296174957978442649980472208889729706568342914578673246644048813,421296174957978442649980472208889729855128402217714427461107094446,421296174957978442649980472208889729874935442846280511859493082031,421296174957978442649980472208889729706568342914578673246643917744,421296174957978442649980472208889729706568342914920949021106672561,3451258265255955597537196825874378768247219799513030963323966800171955,421300192695449857146965771688520080719513072382370189098484143028,3451258265255759402188640028395122340217345964666014850644368126546870,421298987491916662904259115216950824847561180730124852003857666999,30255578934535570723768,34682797512225863111609,4863988756925354940,51426725805369306701096675414509484098202934779457200962573247,51426725805369306478029333066956484321428374808116807490507714,37783417951811477476292,32470161148247404024774,295011403236843491831714759,19797969280834683930489893802906569,897986070980790432665326748704344868022670013302510542,3451189148037819273178185619650424177630279464254846793377923802239954,1733320387077744306186111587284,28272990814747075793692713187329701695729618109266682321802690608957395928,3451222058932557346010191307196927626903451281594479511642277252862938,308303093296032159240262622,2525695107773648276458404778975,2416739461273719756116578145248,34240472021809630516194,30911630250966687422592375340831716,20447046011897116604632826269275110,3763492480381300689674971223015,1897349295007214054685612026198694224499750936055020283216333859896818885017998312,270825064199759061132022762,2436538038388332704989446869996,167502525477800362327216208234809529327,231610021605867615746807689542560533872189152310667322654710421933482143290353,99064255474,27156778182317086839796,2436525944407211570107343934453,388084079814264776556418038,2436488466673677744489534297079,34978377824552296485880,3451282950235041279999834260905558097453169930299934492864121597760506,28337333651061303841787,696981374102783355927101626065837685740540,2270568663593684102632337347571671880045567]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9563231632923629732760762725978750645841507469986250932678872228104505760478681458351491661799709566597472786238497194959793315891619221240167773995605541211164902868548260188466869428808940757427551349396287258255124709327534665281034191671752419088559587897667080440350434407771094776146198280194436622589375331790627142631819689620567597128385643729212413652063846397461336945120744576283225749566986676172906772841293182575419356781934029818975967734507885747330908593023402905875341711268686695182173280465632285239652802833509994260584206024294403604472338095945204431806383693147607924512963284210788125455854103706227133790223946409145560624766257388892901225969962101117724789544606194568229645746362674876310777293785277756795115420957929246235760732634055524523495043053136659701091130124660399414696886444403682014322175991624739139622315036907870826183165498334855392612037876220379741294027718572556333004319709218238782445314817085382866380048717661113021769940433646605150081858346068156558258586679644692696560635956069938832305779986621038543838459323363924518289806585143138390487730117996303260221162064355437964181665117547003200612415225446690508727162865504009864827560171274995924933811217060307401508013591030874383146087936535930664510787633914062518273863860987656043730883718164360266841828067071895317362531608958723563107761849013351142089442217786722147431961654715785831392927041529545978201278976816464457120788417884429156179445256752545839127834023170559459257370259481303959637968572793783258159773243055155335965631435900749244985335656283427364220057681321773453636088296305569188601385544494699687863523398814650526048572588694125674758343769415248146779653122867176834120932751646873264621651150927047639201056081891507927613809691009356298532018854212539377067130003171918638105970664985219442436256537046658059319681895577674599016881256117997638153636491087408439027937903384109134741735070442838750427227101116644965500903320017847930202944661359431167771754424793829530944000073823884442906845668444762515676802080029711878944758017569491897375317531919059304182606210826320009775960471504630602936738099381678987724299432198165677097747856258763253011761276609652292195369213320653658692081967825540385507707724327156058356768243234672688767395481352701414967981358198367516384352379711411424417384085690488122783986910379185069134137214417016726866727229571203317185328129648662751233818612894987948856828477869301062910253471741361331729699518170151161547066845373838465302720052179401971589205241462656217106552029476270459923235405497775950469050842766051055945332994064513156003788326658311232596783257337717160329772062471047843705986472865573228540488881717192333172149634220681823299982386675053518222870435170256358151159282374752297610413516526207743128913164438068098441321847554205656875260355358329318001037047038703007966445414766044015502579129621275434591131795950173687604755289427494011176462383350749248770990706476554117211437452014970820518195507873913851953224935301742622856913897983783811927146125019714899520007123160920374811125412162010883825021191236063864805033086720342499484862475793223156068604423793166003062636966246515779130242149726489078493685381739228434123286451194766570661788702686573933759644654281059167948676934283791515831402618037017257062783533491055152760478572394607369391863751631577687333407297985806389072452835635672708931019306009112935073985201923753812624880018807195623091041221796993766170079447257507211708680655260035656429542802818321922137794473879071349161414754887666387501371554380945973833085243221442100566042023437072714430723377580291926733752671088356746097014298860189253895493)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [277154422952952319775224271699651990528,631635856185396853927771860912690896704513,2535573241531253212169137591301,279289906678997778231399438,680636517184281176642360187802761217315856,3451241811214939372428082418928774869320208272081606753404095301063697,3921925832277013384419533460505,37783490024808610927646,305890702469599640033039391,95841588256,3109852882245806566348700849185,317309547632615659758158690172641915485339541842367526,421295974360472057022125005426462075384306890535499548220445856834,295011108088942715088802885,2297837972314715717163786212423,2228552016921805903403476980809,2535609509748491449034037269578,2228535091960079097015898346572,309522645467177120492655693,28272761586082584593985434801999174129560193408127475449590741519230735440,256320610695527928066380882,2297896001934901052658784932947,272041074704264614342399062,295012731672674566862410839,37487080986365644444762,51428074437366421925517391529034718974163882367521023608656992,2436495720228595419067758449763,27009258248725089686648,28272869493342773967780495229356378220555039694176402372410770549707805820,25962752021863400093072131648689278,295010370201167567220511873,276876482834883922386097284,2535609511666376301565629469832,309522645683378491520423049,3109856503562993133419739550858,680641837260320210849177688211651086849165,295009779833293012843762833,2416720116099134423836301366419,2268172147088005049414071227543,259947093583189105867265177,276876482852898333780481178,24339961226686310250395827815453851,3050424501049752422387882267804,25475944474770040373656479777920160,1897349297326551313096937399558236666032559242796183333776533544253126895082050722,2693894148418124077380078539941,4209143638755366494642367698086,301058541308287839143498920,229723062631075845329589417,301050571432054504695731370,34093618750726335108271,3451189148037819291137117739172559236517158688672532538910024500942000,2436487257009826217531498337458,28272909951365735231333854406788788983377845356387586566231556683808019637,696981374102753640535768124729758623339705,3050424501049698372593137063099,3451282953047182782622721731718469855858352232521636661393714878780608,3451241811214865803662654796502506139219465445031950181160180944114881,3050424501049698372587767829700,18243686561005654557808087485114705637470835913,1065681701128784267321395332142932783121537472054203600,696981373615975756849193685345395262067922,3423140386208715990,231611678362008281179435498386994725551512200629692807195913821321967005242590,3451251684643919665163588004440249805524991377933557707547581976319199,261155133526676654541411553,222466703393909317098968291,3451282950837446812337379224396680487525748652437207739347778435192036,2535609513438380730910772794597,2227012519653604516969650643044061765899494,3451282950837446875195103367445167307737044517058466919903630017860839,231611678348552993829772510250674026614967788690033297214701327481326498387176,309521760167585557207356649,3451282953649784549219843085046705640486288208467462784062262192018668,3451268142502051416185189266222256184896460160716416195007885608391917,35273525729731649311982,421296978745825494062994706890354667158956779057317569889616434419,301058836456188616423281908,631635859755516942799583184777927449515255,3050435381382074904257051628792,3451291176552575303999028560890464318401722443911491686894567347885305,3451189148037819258209851002498308194232307587800532414661344504485115,2535609513438380704522493203709,2535609513438380717724418381054,308303093242002159461766399,2535602259293131206177143952640,309521760131583148199023874,3050406367162404153156858975491,231611678348552994231629620958690821931405356593466210539044968069842601415941,671437375683057604647930438034640251926948766224063353494144980235,3050387024349290319090063021324,2535602259293131225964594631949,309521760131563356989199631,36306507388855183971601,3451282953449383172331892486139179693495866815103110899545600108696852,3451282953046373613003061583071447416841197272787282580109189818258713,421299188604293653930993113180653351783184114803179691928750298394,2466271568626570575564973413659,302264220284781517201020188,3451292827079328866165266769282510822226832687464130823693327513589021,3451291182378069038345852506715531172226246731558313563243293699380512,3451282953047182782622721687040748232914322470480740054406758084810018,3451282953047182782622721687040748232914243235063637620526081134466343,188755243625473333767035448267299755304,28272909954657347756912483272600702606716191457288738477702669482878997803,421299188604392429519375205937591336837497571433851311978509145389,2003805897119490486601946643012169627079984,307100218206544119538947378,362686601186334227162305844,421299188334640289618092976285580967447131722693086417625866999094,3451282946819954582117980410211372855358235716450072855935066721129786,421299187844175865661512239434913226316630759728285087325683619135,28272909938199288365697817218135865158906588898660630975998740010158691652,281713809660911340265542981,4413800345921787210,2228552016921805903403476587852,170161387176995477069626962895728022864,282916093842033505268503889,36158464879360094442835,295005647204103770776638804,36749301299813494134104,16414045439516299805913073099222574590314288480,227304768017763046341252450,37783490022612004640101,3763492480380868238557358757222,297422908529501671079777639,307094167260240339969447281,51428246109791707790860108605194500465988957212660146009183603,231611125979656081617270129057834258576059271541861197064080844555098978162036,478752777568851908727477622,307092100936607737649304951,223678285904993688700589432,3644650234838800546445638767994,2535573241531037015198573434235,3451189148037819291137117515996309915712129277997876884303417533568406,299836036667092439093908887,2268149173217337386396398392728,243021246520722781740602778,1822468997524277513190264509852,37634654943364911502755,696981373615926269470915496602098283091364,2456294298081114071727510853030,362693684952237913229596072,164839119993900945208047812320952161705,28272788546028849912034452298503952167420876320216222011724959313537963444,227305210955804592599897526,37192960029470452225464,3050406367162404153155515979193,3451282950636775716234236273793147284543892014836067637984986031101371,83084944741267384262372136243547477441,37192671700111676970436,299846662153929443692811717,304682366351142062699189703,3060255481682175350000681489864,304685908918776304997504457,3451256622161927972294462887863699781982175354741738284212618974893514,51426725805369306924104126733173308293637082309803949784733131,421295974385000965142038988227725071426683891659083857611208431053,29518339688731844580814,33649113238778796217807,37783417958408547636688,28272869506508619188043886951472329887337183216363941527036554320562001361,3763492480381030368143943833042,297430878387744801109087699,276871021877967608932832724,2535609513881102575493447620053,3763492480381156468933510469079,3451282950636481477090390067744721914717395469375077372808066374211032,259946208121428378947196379,279289021235282238562309596,10385831779219303918541490603070941,2337507670653596717376547755486,2990941722028486155076035450335,10385752507535460148077245159085538,20608176124192823071773857920718307,3451287879114850194251877282804318141983196463956635031890448633042409,19960248367116178744670220459283949,59819560017913150879960194246011721200,117291216067192362033103259118331719844494982714865,45677100554759139857347120473027383728963020068338,20203716508109826863525316784854515,231609469533551510039856637971419830999580745705400014313278945436930934216182,1677068371670753600593998911891938563757565,231611678321573298295179440313921814155980469402441681874470417273101802182142,85075865770822369042751486915555169791]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 200495381499526156375377266767441338959544658015220872867302203882876363117723140798170434135163165180438203732245302006471652796272060261453382634404888337164956760288549379521070879369924854468666351558072272084676885499529195898912502751803614350097622034560805916345781639976313038449598280576526713525035539603871374695538070663356881280545605830134857703482513963688785105908008991986529483724194260856622912731971133126110290091716534368806447912579833539620368845026721394454611860309383661956266486019534251207729987136896537653821395065392703359784570454089853320769125247142496043230465343697710005717970657418466529923220389708627189690974165774097292957461868916811627027859802733636467462434448549138881894290943299976982972794181659713469833701181904708518256257782368213245474398541510700601157584324454459596367171122896862661132781510367387243210986911118685523044941755563342600402186647941680699355893304688042591859124878645776832332303741413293519527303188619758965571123577814715791309586054814404068857031967568301455445616541421520810248563373196762902737993217446162058211409631886714252826399632918475696551545359557669705212353308733628113959829896689198293820359815556449144610037598435993748107092744194796570225390149225102376678839784084325663925373270177565390310169972376153264639132981446406855843786645997996543030869967016434705874312138109058903326001199864157117743963055495993358542108069894538970992946164945869865439350617029269767398845915571349541704864726315325923412041275447732071558115433935937184756961161563066510776822416550971342636013379947148360666142521397129696756714988518431635855363304239979553569778656960996958391803485797733162215788212361033581934164328684521407021735296066322315218488029340057474828510336237303343634227813358265967256897633863955323764665248742651093574779912533548506372599587489209374820185779345937754685071483410201418549275849608460682907262414815085161219692246895768972325935169855785071729612568218265579007163473731859172906844813211009640622532833698402791297992741914977004655368806576704507561312656655290573625368643400755599296829533618947022845940581956939147509466027547245758391773949574707070106511472660019407676856486726131109618319377494130504497510387537531679743303030214213224997178409752818159610436132833862302671623522945184384781240829658201036511007975281534051325004013772709927611381212383142318416600304181391715727516311163403350954357516785393839732092769501241797016593083915700635710595440872098793680604211918963745585330623889863004719337188434686532727867737344995625249038801663280258528565718073569444941180507309556228621762412860222137723998445887835975273758392584512924602341223068783141069192436788325515233355994293019905056899172192905300653291169339062688622741720610941381984457707850976913367882741847624600392183038837051397342936280687894115054674425038550237338448563265581447647814779654134816129260921772275837131498011649086408787120837069829856193817886873028794029288087220855420767212766897995122578102223245997763392593509726302943124000545479105077810652765480169493592093789651184772207598702177251102518144639514330473349847898872554163920873149283927590211642101637967563535742765424079243011834295675257423054160679834892298743803590308404865746087353909861097591925163191379775507649396239151088017452066765018678775447258692736969389296001388507804050821623504208379629759496501856307975336942581378415760391369172940138990615952857050534884605319507845751248236049006701001621790441321086319471996743526141599107639096126045308184815722528922538641897170009717977327040335434967033613704774700)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [307104349142302923820144128,309521759915375181981062657,5174388183709379775396762613970846725576988162,231611677917108272480951494444519403828660621366849102662778332923626425587203,307104350925728376260302341,280504588657422124186736134,430393531643407235837728264,307088411101351443051353611,28337333719248204764686,1350389322679107626046644106750268573062679,296213834703536110908839449,3070233967941727076852239111706,1897358344135608800834630598258213528788178978746798309262976354756394761409959453,31288920899224704030239,421295974066167062296378042452309218394883586207954361403466749473,28272478506642177679676811800685768611738045722926729869005915585527584291,2079954478262417324638456092196,2525695107773648283055474546213,2525695110135119790055116445222,2535609513438380704520614155821,231612341010555516036210661211341619817751356672231522783531094912506292246066,3773388737547332177506926925363,308308849382854663074551348,30830500677841897104142951433803317,2535573241530982873046192789046,144902809665431031188140395932800325175,309522645611292308568741432,309522350535486500937537082,3763492480381246611295070230075,3763488851832612105955277444668,2505885649293406934004113479229,309522645737445878182712895,3451282953047305475055268633734795485699255733866164976645882835801670,309522645737434879845340754,3050424501049752422387882268243,299841940706251268654143060,22433835080338885350998,3179184780067605682460779091543,3179184777706134175465432159832,307095495515865848395830875,270825949751560991858005597,23319422911065019684447,2832519253416520878227651761761,24339961183164980852353369560454755,46773628005604124896129375003566685446248291571302,421299188334649269084152737353110411055103776878770901061691938407,3451282953449383172331892530816901316440064936989350318249943183562345,28272909915159613288879012134768398335577324724719271817892141095512872559,2535609513438380717723344639625,696981374102783361971730724138983559173814,3451282950836833802146583954316606076415490379127609458168152595011256,297422760703314519340652218,3451282953046888543478875481057665053229139373158381863482255627163326,2466199027616472814692344633023,17526131376891973987564163433010880,1822452069906255648387078723266,28272990846016885152118827591402300865014749917368370280928374623420454752,51428123561032079525064155937611611595923189212442052277999478,3496097430124663032834954893175,279289021235262444668557177,2535609513438434796092506740603,2505817944576991548189960869756,3109856503267827194048520460159,301050276284162521898817411,4238861446611476676781947230085,231612340970130409392316403428126696603205373500699944455229232297850770462604,231611678348552986195909535714936094975364522495821847626846703527272938575759,3842681952546502449131768649617,3451289536471703571450717449777583126967667115731198714518632487294866,309522350535453511024809885,28272990846016885446357971437608305734241610454555090856089341456634189729,3451289533056641468327863009368375144561049321061324654992783523026871,28272990745628853517283047708422384122128743475179742933869967773639481330,231612009672731985103124937856708007099974249182870655649487790140937768114169,70000534797267178908597589283666726924500701671752170705018040226240775283997528926027902993459156991]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4251784031077594545744217012258858288455272806393452025564799149848172803745539943803689715133184505345481679395264131883468047346842666959030626934863213583379105584818118924407718851807981631997257679992463263421977419147546813558710381639278607980881524930580516975203827234665735957628284423231708118496455684104851239271783404715672879402996698697902254211260934264194282312144859179157937369122426858841697293593582074173968006859242008003252894832597400506633852406367450786522913789462510016307247498825069925708895295328435091850309279823958953876756339617145870697824994208384446448529692398278379113148336692912273131857682505295165662065296189144428470993473127239887330304217168914442792652460584351980206745127963028996749194220833433000021694877259475574990131133473102565674345811959448198311289797363957821139896119660958551396137989858544382824230044034827670568152482810572538793780355527085312379416752160637145735456870647238477432006095455656755199208195043083696625919073190811676668186759020233119818400420664054352860736120540890814066838861697392911737009804492048007958559962229515254248510493597884400979089697854728656169835163185793863658295116070377165537885634459434489906057699273021451170408066193312065095173826030177773087600409023321156148644474136658022115364422961146689356766164745037398338877893456371349964564996155136393138775103901048082511877939378369437445717383028062766845825299256086884579853246312386497575865685801314653145472756124847404374222711910639280349291289429230134859244450318531997147994354033186577647596180895847910825474980618993415481126838424312754514898905936892572603053301418934804844860010823139439435315026158767620688807276815249563252791501715812511638018776853449565516736027103205480503061344666215143953823604835302586335328946410204500461407218192788364351340784599388196121746522990337727515191523024872569428361836482229459143634288584529557670985152548582099861853901419662234743963031706131319453233383431787433392797583371173354546929972951962896296904116751151415118674012699886416185088406884648835558575998376260346839977884888618932241993119514410038684992758619753696197861809248880727289720648475403992288301497887525400407867067461817709635119947722872749007849262197554311679402649771987427758812237802931504960390842047680448339300472080950862513649687496497739539127203765885103677127059694671255721488373624138975064480278799241619048928352574462857215027727157183768681348789882469170368008926425707887200351553837456438476274500636336480191323773839671479683129706093419059670113328054883376318518140070199203032365281689730132501282402511316169716587795451652631445059014954542207529020795990121575928503452844503601622617388831015127783035273885508822925050023339813911342017721807664007313809313568305159814661454602240882689883347360459813904590996042787132982632709986014313706790370088069800572054459315233952977473355314210575680407136093037280955834326920645557370811336029980505299856863829090006545280813935722942665917116655104020251448335122614621468279540252255682891586174553911571294962194033852649918700518709993528767916150782)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [305895130102515090966091804,309522350427345129734838431,309521759915375181712627912,86176733385,2535607095586795531653274835146,301050571432061099081242828,28272909865788852065369650018172991331348908445854124287948674617566468301,29856974723799454220641849069541583,3050464403865959071168912333008,3644650234838854561046080100562,3109815400085126236027799541971,3050387024349236269293706844373,1812555803146926324958976579799,2535573240645719407047151163609,1897329391916687164257065828938188993591164571929193593206837746223724954887788764,309522645683396053100894430,1897311298960964644500791967277447508080269099668505376895904091375410991807469794,5298050807832898305010736436125555530664735981802451763764391988828387,5405890594501500864189404496473634053359284559492614053688806429825252,5459810487835802143778738526647673314706558848337695198651013650323685,5338490727833624264702736958756084976675647297852290747613284622833894,5244130914498597025421402405951516269317917292373398743929421986961639,5298050807832898305010736436125555530665191581218479888891629207460072,5513730381170103423368072556821712576053833137182776343613220870822121,5351970701167199584600070466299594792012010270647532908726599209326826,5338490727833624264702736958756084976675677021713188535960676259502315,8544730459006432107553795861964274224414518861600355558467709666052024110381578859517560874014956,19489294636438305707305353044839759300389859724765806868664270550407682957386822392045,3031252380862857524228447434510214138746434502883449426230882705798099170687654127,1897311298960964644500791967277447508258696839328557820643509920258256673041422576,651671231425002961999845820160655147837599823518449900509824719091,295009779797226828402890997,231610021201419046384052048082724358910005248311995607590631761433156490107126,308303093241988962637879544,28558900489821458171881489800272122,25962752079892577376419072032872701,2228553225847157128277437028611,3451282953046373618990833791265165309250990601204255582537022438807817,696973396706349789276969820066295390443788,19960198792695831695346800077248784,2466271563903627561578576091409,43843343983961698997043777259926280536162388137154262618446977200841496852,3549170796561996054,309522645737393088470423831,28272990846016884637188351777504314648707914489606573481275591773912471835,27156904261108635736349,3451282953047182782622721687040749562467024975941011062798759052613923,3451282953047182782622721687073423315993712883923330039707884984899878,421300393930582136983064791176170154436481543907858371725277698347,3977013421142516955072052696861593627656515905097963712190315086616876,309522645611279106643564845,231605383173947527772827987968504963383078080900531511401499943131594062469423,31436566948994058131762,631603954388920033909855359428586725710133,15543196623103020423910891432279172827760545537745557537962750476060312265420174694717,9024387426292149115675112204876121785485342576423749032255,1897311298960964644500791967277447507277300702426907115676914325677082738952378689,231605383173945879455663081944874980830685510768404572369600123055343097026882,374784271350003903954622787,3451282950235041279999834260905558097453090694882831770753068495706438,25962752060549764262578406019602772,304685907207250112625547605,33059303885337755949400,3763492480381408787072150280537,653316735982324168042000789343212254884278597491262030099381360987,1897311299181887950504232977475294001398122715196614806937114668898082658970933606,3451292827078053817900817435215625605363104757416422610604496367556971,304675872592813963555412333,3451292827078862987520843583747291507837095813309649207349299941644657,1897311298960964644500791967277447507544909644809274593377761386991989085136099699,36749301304219057396085,3050424501049752415786249099638,3451291170123964836663961815913491383823889239452179552011409843198329,3451282951440342818078346828385725727405589455496241927837436668713340,1897360154601413890379147958722345216013448692577151316517155324036711369422576000,18094048757777163173572500498160001,231605383173945881665497239710119018020543456833145814885115536643266536970627,252571494337902819915676777259990653319,307092838319823579690932616,4107749086650341770,4107678717906164108,421298584727478792726305602703113694055589603676061049649030928782,31436548886215157979543,1862084288445315304944275397019,22716853391916786698027702912457116,3763492480381156550302202993054,20122368936631224314107737525557663,164844231586989370251022791634277112229,257528356446190115055901094,297422760919513692418054575,2456294297195670428757219088816,37783526016212301486514,51428123453277756057112688109173071793855565144782717916191155,301053965632928879660014006,3451202312877869491537685492179123683957886261827500450079910416259511,37635303532075701672378,3451282950636898315877505544836473762164750591432125062862343520033214,35126762546024131369407,31731696813386354170304,305885979562621032960137665,27747164064665387047362,308307963849053923833485763,308310325320560923475384772,305890112173789270858406341,301049538270257989645081030,2535609513881066546688106076615,301054999191141112865397192,259946060457416992473520585,28272653782501636297464716973978174658528762038967654511772366518904854986,3169263123504034425896656476619,28272909951363927426034062676728930521596408699162778428058017336965634508,3451292822257239685123846608589739328339607046329499346213918668659149,3451291170123964836663961682098129162651187042764913410126876673219022,421294366515112612510832420409159464696192264571664803308607281615,85080490189922562566457277885816674768,370025925398298037625542899720485124358693623212215484188860012987558092020177,85080734004719403193791554528452843986,7302192384999163925776390898784723,83086648701388798739528118722262112724,1897311298960964644500792016335268133216120524032296107027314771433342677033359830,257528946796050270118877655,231611677620545568133155273407798839254833624235023244895751599664602029660632,83086648671663730686843616574586231257,421294366735803944844434952745163126318469290135514219488893901275,6179764390170109037671548957101798689747977058951430445544,616828732170524288038988405889942198358899646971280270542176646323213543945277564780475261649088361219302791549921302377349786228232080932419552860757498367]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 200129097736656512996807069178342207044075774522081537275554902925270549849169126879665020440874904951170312444325022266090306836083705495408273342217943932301191550438404898572644635455782106145734520479840647139249316564664162394717091786994450954089321477375700501524086710362865682544142907958290060265063979427210511076408561606359609048152191321004950022739118410357394123682234126029675373124487273215895695307197801924641532126316993578378861704010652075925498471925593079315486014720247320200704135995313225515834122661391772711993341384764643022657499981011650590904284147769271751876524957359872163253868496186027932285646714645580511119369554135673060511987554625356886284264211925450023753076167583230108960755082391254301795464668900783205961962327275737079785857699971297176814048368171479913624334293857922223409083424648614510254809333919147853706490094203733705817964296378091521889383639159362767801025699099793942191354907693137973355479784316961057862807355787818932163792034867345880393774791166084116713837182999094598502690424849744636557634255982038992512756764285935990170866884908596724739410229030046924859296268417400679130426254835741418671331688692759868548560285503649401231298816661865961967030268019968334011933693148508263576398298930760845890801497968827154252863642314467732450767998060251512636048189709598892296029076999780704861801174628972154147886211565704780837764547015599028414298615020491787090835529500797867823517609004565369571290961873492514777998395508378968094268697383101318157955071900795131586597999250325235260980900659084850172415817738321793222469446776819646868666740924737282229233495730937151347385265406291077832399874295658126939395976217247102130019332159596261194391003876569387011160113350445406019726750255680281392267328897744258781662567879983805249329487986456009733466390678375572898120196873505671988832059242534883296965398908111685404594983678075681536272882838739347580692165782199757212317475629482208928274763692064874997351842671482311142857792750063901699545432378778394320011467574713307211304896274018714730047591501461517766694704525119126167994615781010689899716392917209083039191842333121179427016290739407341578573912755517597752985304007551261293554616066649125445359402670432443083044703642100857699256174054739541271508047713097781454874223305431793307134863519856863916608588320445476141284746516310169509756846881072122839640134617541006176336912246332500712337765751591389574826369487777398067940253505676279843676423325208843821553239167796454065042654112396179050155573187097474469060088114507438496477221267413954459482697139476082260933909101838581605866418526413892012596429590386942420127418993937046810775813861978178906649445450013743116970094568805634584789899267160182381919175044402045034609185465601984279904118146871804911720531176723397062923086631385058762090709193590580297183101870311788130125125296316865073054386281393166807433549921362494424859792361969904768751620843065105961110069782929614485351197916212242586902216274255782715822772725356297843817183748226145136853338085601491719531250170927039960759429994122803644522354190848326851115403665042797326093935553907050812658715808837917647641323931307442289993243515789920481900074248087887594854285955943961711958435319661847738853478913086657278384766505024910145714338091603861567999084568317462935599248046237435623004573130757811117804027639869461403162127096005919508207596211357)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [231612009659330996791892687553715879482875641420867801735541758371008797776409,9168609895973645505203130618911259,3763488853160777663870545041949,307090920453117391762627102,2268149173217337386396398950943,1897311298960964644500791967277447507545045758421792969778429911000406119743167011,28272977265655519966513010582524775490456781152517626103641842368606804517,301056327572893806116510248,36602447800010035337771,309522645611318701143824941,217632328136715380398168633,3451292827078053817901183435100270398210156301239124261094616399780410,10385831787681784655843894825720380,307095494650952598994852413,421300393930426491442970943663080673627666676218871773374713338430,2456294296310046483452294601279,3451282948226074410701904609754057153261621803550876275146920327289408,309522350427358332196887106,3109852884902137712962876283459,421299992196014202283784085587305269590823567224847333149614971460,1383059085762816113497197469761749139233355,308310325320560923475483219,232140323812314550784957036,11329823993365552981605372806435495613061044848,2178967920445292723934438005451,421299188236494724123224464904249351055023389377402451972662401749,295005647204103772118817496,15543196621294210700869544074871462150107640668130454106905285606261904671287390149342,259947093583189105867463391,231605383173945879455663081943047791513687442575041482479390188527832229092075,3451263196546490385145826809139546375760611454474700184362718472870757,309521760131525973862292327,2416686261896018120986900142952,28272141500725815632995268519301637941960871195452369981003130964540824426,1897362867153666691946249602209589372448559205157635867852780255864397066405321579,307095494705147546458168173,288967363785965592708914031,2109692848188682590625582422897,15543233656668264712690817386061995220737140918184765788939260496136084728391553948534,2139382855178826843498389609337,3451282951439435568743705307633950164817585129036403715860772645149580,28272990837784541036449544229902958204851291534272973710699196926408432541,1822441189131085194763027258280,421287737797585358668060897980884727574699870664833444847413533626,696981373615975810048128034555024592477116,2069125490060475883376072430736828223790013,231605383173945879455663081943047791448365192557446652833177101636246773570495,256320611199975067870862275,301050276284162519481883596,2525695110135119783458046680013,24340010752750362510993420037790702,3451282949029028502355219894331898720503352351987546610266769443953647,301050276302181319259102194,21156363474580835790138050458648646924494615870045851198635957633863382562488041376992534907250036894916453883925030476618751]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 99875212195214450328278006618295471346675495865835956680143236069614048305034222957439029962715522761067228746340054182758583894546906737413781599179634695085182449813707193513716197413109726548726389703755670850822386064792156227832660250474270990497516853384577143935878890105335431453503440587851382688870050020302808734440626091578310472456834532456803541704446628059267276092797367948154731847401003359802335182684322710486615680519296193210524414901952520837357848079484640751470993855404709809438006124376822416835627076502477400454560080898092120116639095971887039341254797194446554689999936720718793926483516585608462003803397620279886344866635981203520038856709527188527379369868468459341866905426069412901241683000245218737311106154879572023402721282222727314630092914123379137668351280174436482910106508648224807053553687205108552731164910566174200484573843490171663702951968471296535216450891333552887629303259529640194296470343945499170761124738820928701205990050855696927585649435022879802954199304891478731681686216830530054714909172759843345951373516395723311391009748643682221540095691910805065657700460541134468684968866908869640263718605268750752333389689631279926155195318424156449620538290231194758075501187366461583685504063543097967230652609791813275692554495580267637934627809273636702550974129781742872682007938081613774451862579211063855835252001304524027489782158338904605993750290217242221835575793255910589807612198510253734673363075447422644686687894231289631319524418060486599686027228948027378872223226697481502823695888474527570540376969257696501609117862924194489510019592777942410194862240249863557804998767904355754455763728430736452669250970089599358373233930619900765032476356495537510828926221484013885116841741195041923605493540594652752121378967507566375588833015346481574047749389316667234592206707806723778089263563429809743781886891328100118143240845012048881867597743335693982886090995931836485057169084347039103653949939471116772830786649923185138688045139255359111386434507507788596914625455464049416323524871197078905398310406813344677317922273111120503764752027582737616907320011007483729751087657951784580439653900015581214606692221319785490235379062644599785922771845146261751498539179708079977818428680075137986445125599181678285498793514461384660161915649219917149882485542655074550848518952705001852212541562300620520210564451377341271133055635282070554022802648459304578912444979140351128533666007589139974141073107991354495419140394298852919182973321120439796198071612613608988964166087829806121269942445694561385038549518868002371862756676288338917504415214716758498545754524878575758680623164348098102861568297781685329900975198592531000782538268264952632583878599847789084063627637623987208035171308779443521475315635294272482982285608723620163409957945373536669622340650398296141586665081488003364379133098607698160072807603298440688726609180929135805869967232826663554841733832249881410351178856045757694275707621618667098420345212064143059844057012808930019179389760979142395564451947788625198405315340851517483152320441979850155602205396395184353183248)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [307095495623939045312994412,127330231038771091405255849624655817007250860035249121195973972287858074768708425703922829,29856974723800339592255804840254621,309522645683363088960822482,170161873994424329635343754962667838676,1306838495002627783661404677102453683690711,309522350157131355680283864,51426725805370403228738087829863182934828405649457370533108968,1897367389730012782310488937062367641302865599636492348806761267578249116743277804,3451189148037819258209851002449306204005377958940245615618109865467118,37634672962157171809520,3819448341754453234,631639182581711398363862623775738125688061,15543196621292112286894096916675495350540780107346188596979731318449058973223600168190,301049243176385011509763328,3179184781838330948760569814273,276877220794718876200475906,297423793991242609478180099,20284846164660682256897749648841988,2535609513880724191750686416134,379619974628471217819819271,388082455365773622042762504,213349856354515998466567698872810675471,308310325320554328553397521,29856974723799454148540266781777171,1742394604990721202857968245374876093259030,3451278015931056282727606789242884810116889235767493000337029844081944,2466271569954772120498770582809,2258274672583627942038856703258,1822468994867730253194719403291,279289906697023172663287069,211586961295182409473629470,301050276248127125394169119,3109856503562993133414639050017,28272909954657347756912483272556090227283388740974836213169934943284272418,309518217960358054099688741,2535607091896960308352077569318,3451282947422629908501063326204809840643474907236712678081478847274279,2535607091896852204368834633000,15542774161088222367750488197818516547306459332872569708767766235540245891841171594538,37783417923224175549740,631607277945756658586032111525663819472174,11330118039871142568258698216624791912475991343,12133042815827785082950561706269047261133053237,33832327020622881016240913838120246,1897311298960964644500791967292415842965079158694701852845830815805084998689824056,1897368296564471013972649020879316985362072457562854827949369157152039378948660539,28272909951364128293289595416513296029922682567075240835294406476777823549,421287737797585358668194702447424100116035887373679227235469598020,1812548548557297415460753743176,3451274715078391624603540043181541398685595669417322044965096775720345,2773102963397070214430432927142,51428221532991640500097266402202295623264358522198292221369833,573432622550451752028946255760783713739843287130873369554007214022714786926880695727038115754685658963439,231607702214646524955830025490369983858755554756921393594153313942461556694527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1836823748272925278787196781345876381153880023459135966158858290541613421096060931445497458162771689586666457550755454768522205812988621879676335963913950836160246479455867264026811865505444041159427722619706835097332686258560652899465698446244794667606665572174724589905785066438228148241258309535342276134387627206464097435696533804337328651290646556902388396140176235756137902802407295729792727164755341976747012147280359864192141051879393159551811399259363561299984990827183397135749138799238731274398425757059380069943937635026222144729470946040800610104465244219442743956926115893790802002332007338987331323832880741149913884191843631255039340571349934464312261265290205052250961897589779434975869218785138228936557007467323602419208394238307623951283941370164687305028545701022715305942329491387282862642861085699108631039902181932552893396167472905182767606781257220539712448607910526627160705658524821213848912280712497529618029729067360203079299278347273314307700662951307247233327681970300814579264442997012862510974293165283130616710837044126466485429616870877913945960785115944280922640014397140366944717277995187749378593351557000099324662270311493846337135566006976281062867914248474139158205193426632231789728747555226528014621640738369722319532809414621586563058889227382911565075036642725588574962427437034954989992380747586661242756831173282351926282768914140478975574353538434149430890145049921157467231276932478823991368408110225371228673327158523000199846720027461704381182494087091328121325221654155123488853023510463900025245605984128016579572180404461301555293577053949383984299730545416492150740187944119313578335987987262717279319207970807685959693348684079729657013839882091668892548520890422851901302302618509168219961414488213469103380035607580252217113262274296903003750978112347601929262353040136878387207035468770726978538454623991530160870943782536212035054576912297303611659757467002202303596864019393167703489517493278764830388691654934456487667371293888236582598329471276590783080787221533517328976888125403907079222192467556196199356080066536557952061472219691710821471547136067662255988760973527689642904795334136656509018867333261383083092884078951433339064254106377610661122401034667750370875548498487751855195178884801320930994970400703705944655606309770189893530029515978320333580192419061888785792666565734304768592302893316098876851660152106833414457440046740514456644433982213918098269421929650506822818612083533505610165062263223135269939309822346410048010843341201896109011521704142986347228218919848227228545353495610477835951053135217936035902387400412512606780606037014772754070202088411425071527817696715479866351271849048927456711592839111164645245251731230026527516877357061402729948597907581988630889461455184036324030086609171032903549497383505094500110361069052110939539485511071957326057582441005219386755933390719743226558734709105843309973174478204964826681720991682241282949167628776801864855218368328340949786787545800242102454274950198732438527506443313245136300173803837022847212812648940)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [212686865038518680231740483573186862683,25962722369331634563323470496046823,308312242935166704253443816,2525698735879272693659459165955,51428123453277025083275673660324431118396347075775625323519790,290177175950145438522711855,37192960029470448066352,275661653156333624854224689,290170534095339424681729842,167502525477800362327216208232658149172,5298050807832898313995318287003950027302049077098388513618787421003574,5405890594501500873173986347352028549996597654788550803543201862000439,5459810487835802152763320377526067811343871943633631948505409082498872,5513730381170103432352654407700107072691146232478713093467616302997305,5351970701167199593584652317177989288649323365943469658580994641502010,3031252380862857524229050379591741605203231318005193573062960358542919835696537403,370025925398298037625616501415007520166410072755173098599195711548688937295677,35273525729731376750398,282916093842033504995942207,1897311298961005107460267662936162343904680498410103780971099269865760323134988096,43843343983961699070645471782322088252615257013808904623885322395218255681,653316735982324169138751503561766270587075606194271211754342195010,1897311298961005107460267662936162343904680515025534917351757203485757272285159235,1306838495002627783660961901197088123166532,1897311298961005107460267662936162343904647831302879291637145202071533233786462022,1524629845277953529493886616339624994545610,696969406425897053925368457537443566362572,3109777922941762106782305296333,3119760032732722245079463239634,2515721464595910457443783286740,231605383173950818781770954948262004871184796131051184204217438628337493876693,1897311298961005107460267662936162343904767630635834751186101085644522872830566358,5284570834499322994097984779460440211965230555665987634358527584542679,5338490727833624273687318809634479473312504849347362425647204247445464,5244130914498597034405984256829910765954774843868470421963341611573209,5298050807832898313995318287003950027302049132713551566925548832071642,5338490727833624273687318809634479473312504852975763450171157344853979,1043057917359205851626344349659797581160663286936731541256529171450548859658816413685368037341,2379064286674597869600624086973433371960942703780568591513445805392067361957191647,28272141500726418308321649773957791493744594187324618450527219560127832033,231605383173950818781770954948262004871187454911600921775647105194410847117282,651671231425002963096596534379208920111811901573949812715275329507,231605383173950818781770954948993023364138809648843886829199479439235161563109,28272141500726418308321649773957764266501076654255523328631580970071498726,1897311298961005107460267662942150847399025128643329120904802578432218188768845800,231605383173950818781770954948262227916755718178761222425072807641599135686634,168830698312856459704648652253963460588,34156746505225290970786595963871213,25962752079892577412450065121812462,307104350277216630478512112,2515721464595910398068541628401,3109777922941762106782305394674,1897311298961005107460267662936162343904767634624898239529734167295489770779451379,2535607095586705468466754134005,421294367005523160036831391814900459795138594069709931237613150200,651671231425002963096596534379208920082092877560319774933900500986,3109834742898240070094595465212,3451289536069429586036259124248667563400356866847583670582206010925055]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 299836545603090633746218526041313123508250198142030881048576434031633708787598644624939439210896798138402115695853816463444238492194989938879356296333072109609376384800972026813691223989266962024301691300285772993788382155702143725769156928649359994607545767479765085083649453553171456065598966556492496380275136291730908162196745085086819596848708650545364372325819786413742134346819648446944618686364502734426720037292530139488439757567531849121364669757745536329224499591523331490134953353122380498154763796921183478551469490090566349224243382183320472417686344596051562985008311732105276094164080352258167436902210264686267111215267891243746501854035151996520140035892212394732163374522529806647411253597640328394480701249340753671421661956617277814928358009840531621944891948995023107950645542417301599215089426614209729902570904955754140563286951469170528631221907216664935997705803164316002243243862229432954758532741148966599773701882248335799666922749483683534111065620172781311323694669133967128564549443637541596714362058821010439373641788337700807663548402739089007808880971879154274413747968202691849545772873788255333719010192682839201575289410222683082255114641080385275887958796090035855266375915743447945253477599543677387259793439459660037323989295635311069557197579056903786556045652828678077155093390296864956744323810103626633041386193316439661182768910793359926835413637820361234447644668453173605293398582559245038510568148808543867649854555787349709503626959820274788255288269192571985817289980825086001143294092475013517381005144550889171650712546799816784464526785550094787888051534917816385810403503895326373134777623561971506884314793384485803895806251948189119050258518931381106384861625923693104468881047743880070021498195306785212304495627117910817397516685525762914428878439751109842435481816309273529569699465799010016783345913555333081373424400266558584905110102382029780275874964115183245436643833395642221448066740483056414307941062948483956443705155740041061843878171642702480986992502519007430878823748754674008327256115805503575800633604174744319882908475031999795068833813363997559177238609888490841905426763554208608486090695039002777905391896795758116268685720410257890909678702789651849887390251739620053917027356568336159615806309464021777823130725038617846594743795156327437316702654480388722517721324734912635981588306015805446780183505697376934302450991771664216418455525686282680840509951430759961425053574374049440835351956449370054076476931116595661688929133408786854884125228432368052443962061391460609268604804261403312451723593564733356032878810582769132661840376987128408731391730160305631937439849075250772154872282669484425150975728922509853877999728164362307495210390059551398945344831070145469459125721055521317650842253564593540654060833888265643196458215202588303514077515222303244101906961781736285910442752201451985137913448817978276908601713048199988875648212152922908712103139488715737937211130386153282181106100713016161981085791092956061014335480212594293795773086439331802962158365306207581065083342146838892479782953989207997)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [25962603507745050016945417319620610,51427216215916832477006183326552524642986004114394542606032951,28272411106775509778551407610468802094896422010626970663379273809499955276,24340129601038763005572956227248205,24340129586531653062113214096351310,3050356800613450082207563685968,301049538270257990450389073,1377629194755591236724185251129220162789463,51428246235517751696093558352564324521567732536518972460671071,212686865038518680231740483573186863200,421300191665523051350581260021743795762434334524108786987609530465,212686865038479993867570970704162365538,25962752021863400093065534578925667,231605383173950818781770954948262004871189449646159270994529922149469026132068,51428246052920294354319000135754769650757396195315026138407014,231605383173950818781770954948262004871187453775627526435132979662314784563304,4947571501159939996664647090872694828544766255220524124671201898831977,24339961177118580614623372737945706,309521760167592153471819884,421295371390864625918012799536203425009478863459819464040704811117,421295371390864625918012799536203424870829579059856873252002898030,421295371390864625918012799536203911886344554242740060766665613423,421298987393824974205927576194407772320106948471745507128782528625,3451251682433963015520360853800578458083299041535874457900398771183730,421297581347601070650407796197657396384577040956058554401218273400,309522645737445873887748217,33797732176031713468538,31879811257309774585979,308310325320554326405619837,280504588657459513487663230,309522350535453520957972607,75109576449610175839352382376325226624,3451282953047378942051952520863626738512171000232715309646983390994561,85080734054259980406329507454762229890,231612340889217653072833132431557249189705445603556828820475516244120117911683,1715311618479564922071091126128691992364764395771084854856129616659239488449340515326987378824,1897311298961005107460267662936162343904767632630812559801279388543974509323100297,680641837260637130753822843051913214599306,3451189148037892859902545227794343482586237918855453680042738791653519,231612230191651950965635856574996049958282863469797902299996318788624405930132,26043228021892487421968038851879065,696973394109864600422990007352034413650076,30830500674212757795522683602378909,3451189148037892859902545361609724314249222729771286201646052900511988,83085918029501875296233543432043667705,15543241038411082384226649418338671432285309014185546395259413123485214263227637473689,96247576620911531286726621006087780107145423849973124036148090055755581183821823724721009819180474781,2371653592963409633093515666568450903515164221382915532075083259991287707253252523,30412125537223211406641370709664905205982971423697157765675728957949379968261896837698111035958331835268575833930753269440972,159656301661702600685718016168829359187446812875032666550351180035518532046346270426997214,70000534548717951930036556859014695483538020671559707967368065387580474706599841813842353862354280957,52913472274834445419654541464792015970749363362098107939700237474110976633671334438968131075238573097170227044863]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4938368217109403128055585334916780644509393620894297921539252165347542469955112951018654805939652034088299770254716396425732485231057920437522067442384802102121804359782575007767718018166964186379324429621970334798804198237617551611946781822233601555042248049776700527518788711892313471169191831260859499364312186977936596261278591498373569888009591794211238099103185776137309942078144996358808634958617604320998132155159908852131750513668097334245076872713880368460630681289495871365682754466915224658210056106941914920217159049814652010614954287467640582430593138885838445949871689340856876625934281515345938879477269036983061527264088974327147277866822679395179759144571403270518063453609611640975231590210483702617707395084350717904600581897895385704173375488521039728684642715665277921646129872970867455360227936121894427557066832313181788406504839433715733114474288690896199736609451567165905947931767271479560119338466602898477560652839943097497570055514866923674322046585991516877203724106177209703743625554144985553150025554302359240973325774279180251770360399987660905528789838005855804133302027926272172544868204692001897803099930932531485629567819231930220092639111469095049959759200457133124703984649125958733926644201402268410095784563741756543378042181724372605118071872725950716018320139996351400062759347950171691206906124692802844629451137282197148290590296281806410612355904573961531500480168076801512390732942080552272755493619431816805169292215075693892241864756349266315175699306162746262085793685158445191275318194165141901191188622336696960616842005709216575146595510156208229268129486947012179714164246039222589312428226145677211009997570032694956734395675419814983733475303962205205936198133052815890516186055010358507599192875338128852372782587676844092711582742028069215197640428860942314710787949213590954529001253727934308466825071847612423342656160434940903226664997601649806013075196429598103002420031155210068664818184951295985105055883348321695353807084061379228339025783172633868471548444658518991360529444262207104809835094171513868866889763616076569486382908371519686737345812506269486156408813351393701152577425770712429529771611735433135088621475652234561989142963561402284027872171518701480858135222428097186064970453058725763780565649294395051802986301607395387110438813478077138218377561336364634605110352185152947164047296516369312027359221892695841524951035794893475132989843574535879018478520030390104154029745696563296348403587813375982656284602557160090853465275919491826885541378853391348970654247130324984344007834422108157346479443753976839402294732962254003505087656655467893042285721441630138488420885857597345776974446824902974742186217113298718758724945120684256018100953848715643067715465747392448634352269585525906372480646886971599232077425942360735726509501214016806669501312570129332393399802444793520351184944574990093465262661509588102028925303850640393407581976939984144310694202810006009432784713335051459343103148691339845939217872528687789860915348399734784765)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [421300394028676817375247946556986769906788346397578952294268314202,5174360963117194438887455758878790776087781985,28272963785682186440232970556725664551760349795808991708198131505466614392,301058541290275639657800314,3451189148037892859902545361598827966617901515722189111153940200071915,3451282942601178239618332668786070619201538393740252273810201329967928,165506330457177641579229992759609926462,696981373615975756849193739388590790517567,421287737797594343249822431835794429518786806118431287982658331456,51428270743460265068722035033688145343173946556382036004086593,309518217960325056939205442,308312833212951669333336899,2379064286674597869600624086973432640942449753755951611898334402440220881864926033,3090490882948668574283044218866811146792940539541647237356761798584839150372692825,309521760131561157966472027,309521760131561158234907484,421295371390864625918012815879062606839715699235138041647533040482,421299188677877386597106545252239147436259938417942532293458830180,4449958886924624742,421287737797594343250357687837502064167103079820007353725721420647,51428074437366421925533734388216677956763743365647219945808745,51428246235504232627515054017402447055731569317955573166547818,2297839182273552999923379872619,2515721462824248334644123804524,156175039006834094190630340430796516833464497244168427728764508073342596008971542041076615,3050435381382128947448821457802,421296174957978442649980488551748911744786359878731258263093289867,588077058089850242918679794960739932808077,28272909928323851154154597313634005473461977856060064720031684469858935694,3451289533659439436258390142038472127526550278240884868428884658791347,1897355630479575385575490877945546966050635867911867588821332207924181904435618749,85080733578837806386502371849901876161,421287737797594343249822415502241304032142671041951931570089370570,309522645683363088961086411,421298182992967728709532213607642814067421748149599246167089521613,28272707727078543809785502227153229755641193483168232354694107486467040206,2971186667128732985179490132943,3451258266260512554556950436100051537114394288628812653109056200156112,3451289524619407524442501288635574934557182159056166484665611951285242,15542774161088553840314512695410578027758125902051719000803553173537151039700715971583]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1863664590537775012219437541746588794211918554006626356548079829018405789349245558287835402698115576204453326399642743727345943101566174518952416593433174013245952551335811630144068492370485308619532450744153630154727690866166071557157860014121175213287273645617141424811618730080087701512506601227649319329374197630964282109849230735108366427688673257639579900473837809317407477296129640140835369334303190492694485721551242926011164042253415607972688223316059629059089077372646753049819928306704191745808228942058958707805267262220497730551855884814348317543180169670273680326056231114695584397440564360134648091305907578492540227986438461374286671959079095995687902147667922495470672433455205355027236302267172892037684544837608414830326835959916851638159146408732964019174289174208380041179482202237739590933519086522956960679546600500956450093812259668514924999102727195406680426661894371755471957184835519671972715366427835314006369809427054348517982580820086715313574953782086279654639110208899890475783153894583448249435130355226412689350721564604818188430839735480791963515720273063516964518844046691833259057734350845427674356491040198990691143516011268921704680460808698668278011051781845491185639904537105080935778213997875726325579529594225427162796774607694223166440607628603362117475758607748243864023563845904907747412392005795807011192329199575230748728601008145790327047178913281420229607046826491442333210671125759891014060445222697745903097997285768536716023376085035924685039976206776099417658789884285805945030040382012982804698080731888815753103430220020970078254744323416597599550426058310331636845433024299107212937790155517947041190197716575926561266227924837659515510698614757900742998703660512502330304211220258473983235238547658374726809210023793724941756345779349596280407946746116723857848321997998906190887503943277022123160396735665980289960674150161470243046323499565065940372986413638228381343165748839522599606956315772019182145012936259069482801898979150966920396834948078434485837627930900613685509824442812186575748079671534449730746232713178872237006465419385701326088886641498083518729459920257278298124557796763075762596242770435237883562089828537782709767610782895021408900453874011659767685565219105708557374774756438353584722518623282724113147672420068542498984230384422167416537996927810500787768549101188811980744508520773593262932101725877744000158569439806418899186309473557726246304735343058865082164540842972545608602886660213859102382245790210860543021454472077315830439305811226560195145706618850125159839811633988330393656084108890168569960935722681825178552981012940238705169884390851173264239805840862469993985318374539573705320597888269214508469429433774413601146493841237724627606534445397263823250558534925481142500078847612323675287418146731189476471707061334677275331654827793901848412096565447645177953687727025000547163890148811598115742263088836363927490251650772086402784928912312189532756266301)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3109815400085126236027799708691,421299990798267520073547520585397330878562275275410947831935804438,28272141500726418308321649773957764266501076584930881128650285575720838168,3451282950234845108597982014133274382291067523712501795361279041774623,3451282950235139347741828264794079184920280383075756593272738293392416,114018988759773503172253201601418453700640929983927574928172836301130403164719770156681800901054047271,28272141500726418308348594385437120689570380920455454553989722918954116140,159656301661702600354245452142925426522234809286150679449146687303240309868605805242557496,272037975092747905303880763,680641837828534723941344348956077952312383,4219652941146872722208637683523164800356563300196765614374643011036224,15543196623103462310916740168407841135300092397600357167033371347529402320745152291910,6277784244967687273505117561449149841258710174366111802439,308310325320554326405719112,442485446296811936375317577,3451189148037892859902545227794344811895412868257068967783294075053167,1897362869031346128745509854893596310057464603447111869511519239098278027600503921,3451282950234845045740258004949147119964523171561122692061418606732402,231605383173950818781770954948262004871190779279922126497491246845725129483379,304672625551501635699549300,421299188334640289618092992628440149406114322554084543822204150902,304677643984659205938881662,421294166408043714268879929249177514887756544422051487169780294783,28272909954656343126395677557517036510223411999320710752134925603883623556,421296175129668826867965353403883958276756838553642380895072986246,421299187844175865661646125591153733327910712530993356108255896717,297423793991242603572077711,2535609510633466722034417902746,231612340970090908444781451058668551065017271992449407755338052910446175233180,231610242596568549743389121635821668076030757436003386644318426459514441475231,28272775140110252677412680419159464185588182343519148144633458486240781472,1548300533113797800938356421238069318039966661573504830043306455890002663114392020945803486375,2337507670653596717378963678376,1043089252487309697400577637630151725141984986817109527737815995891432956513083608229895120053,664302966736151836816661434128334300030136,696981372966463282975254021078151513253050,51428123516134749226275161149576451752895938280618677845271739,3451292827078862987520843672950272301797289488542051802382371183305919,3050424504739119251528302044353,51426725805370403228792539654710571441938384694056173352428739,28272909954657347756912483272689911041333754438806650383803951308657304775,3451292827882920487938031312042862953226296508529662895096686104192200,231611678348552992624519937199123700718009546451963364937703467845353494455498,127326405927637433059856491292816955181289145400701278657508166439511946170428475002627293,231612120127694370516478515647185991488459301038387823642836516420691261039842,421287737797594343249822431835794997594615553708014875891975234787,37635519740046482908388,421295974360472057022125021769321257343289490396497674416783008998,301058541308287835116971239,28272909920095524359076033870675474034539395012378120634841598074688021737,1897345678823749166992496837648056082038303968240219056694365000081430498214585578,421299992195915426695535873540760692816989732109986455913856673004,28272909900345251360769679858423655494991384750685650798866142325546329325,309521760167592166357214446,1383061744543870982590090317456573585728758,2228553225847373309856448685303,231612230569120824994812734352495263297157352565550932302931255201272785806704,231611346673723546534664700121259226724454074796179514481367900990787370263923,573444107519299598255955046664440543449687902405904830537622687094413334188059867646371324266469101676031]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 69015714215999265963605949453492806755426421978506359150984887583684681316092597550583027546275442432938080504544101419998395192513274605875659798749616451439835861454081123494520365338329256843803835633351018208481336294842963895211010734786067281661979095751009163143845899766574122018674910979778109333446531271978381116438433273715715898497764870465132803269247936445042979443865269787932886028558823817176839075776795951617328835926948129423996633917178817494949581258205099189847201517316184713971923371836384508026327926798339599805330194004702601783751474678115617495601889290333153460298100521662940937677227644843407917402000891060311427356023471739771944476921361100279085685263993131687959473393868823445096528730513563687497017302580509444746922492504241761572698561658969831859136052725962020648080789558489976405818662675704492939344157576319430744174841915125384695778859930039889817056623381573846384694618076422710007890569612314569808151819330714324435262099684492865855685288494256982745287998795831290194552561790548199196964686346293912159825326096691098861150789280605331849851310261496379400186171623129278693281748560567819063702813582499446860976048210315376002393656539994652471952390070930980883307251796378725105884969654517810125411441179994708961491564998102852297677580478979239891543472748063660043804930492827985670683238748400634495517567875915181515294183064399091996209259930362262806748248079586254880830353490840928106986062593954787052509014555097351612766807366635160558030141537960646278633618134523344923077365340571976483654484530187826657587092348608718749749381039082464558308056933863090440717944863450150213179964822301596457229241152927849356096415665633692976622531323317671337913959356814377330860861565895915488306186171167944462981414395116012385089241891668651130401624601004164619856024353269726221092945224803199788277142057317782213372085743469580025645523107612817672287208252355691426386829571731375538315797197093632457299446819037688600420450564957433688484234969343300332080926796665889223131229942607246970007785844779808254205913093801814517528839954189248931146917752580251249769354408122439263246557574929187336909114876235297829482244060111202046836940765815374352561702009263588765216191137749883490423966721066131383168539205004510548031615418334198407196788953395258524629970958284060708886785658332949045681012023052946680453633334039073555107576064496487873744920460016730428172334375962338053043409653724919254468047544332184868395223580827682531066104679587708455768661216513118128552525147199351285083140778394538819051329137559315032707286739370474215300214599403620894247825212669782643964132684039142107787773419763700744847495812319914987314821315930336321686553701644823604647057317340940473988707146213168932436240346359639486685558105222610820431041527799199632619709207717356167602612419648832088374227011111696389705404559857331531577754584340171540353131345888871019366177173146799630010995762695778074267624)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3451291170123964845648543443604740211456894773084437740366529875944988,421300191665523052447331963330656764093859225230033903850114262680,1897358344135811020182698103396945955092474002870026739995648265287109827933939361,18743095767405553096919518754416292,1897311298961005107460267712068810391147272965322453519911864415832082312189224752,3451291170123964845648543443604741541171787248873430862580201529747348,28272357186882175477235897123820899808932341471100977537938354773750622104,231612340633076768577391389769516643189059579578043361719149231594195025045409,598938176717083698697919056341292748187555,25680714168521618991013,304685908990877877084530598,421287737797594343249822404609880383182243730129414801190286010279,421287737797594343249822404609880383142621178570107797547579615144,4449958886924625834,18499786111760451003080585176000429,696973397761173752458366480077894745860014,6277847101230105600985800007363822158007366579801053112243,15543174376547986092003918329560066892367406348189645832028648521792796923866757113802,231612008904366922669367913806092684225944188157590482358646285979315139258366,1897358344798392156031149259648526916559366891653448560669285275984735132768970751]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16120904702596106230530409671974194397442653318862921218452095486977526671421655485935662052401022048551219247674053730584760621742987594500278271673853447453059200718848221361614116733446452553298407520041486630367994187387468929662575556023349374181093098017886855032223128479718163229747546431071410289466067449371004057746288185231258980454213658752246015192755909657339952428859569627226515376182574013663267619780789445308309063649061796464700497356024394438913962511788157838854590832235404553397573101866917081384542235035023153830757433721038422671407842455320155898838772405064782726603234612479454473708380057098718376854821767234226752646206092873075818652903770183424697621093695368439262455186688571720055188325272398902809850908036365667500913328397358554474059954484468589645070622006821196041687721822356532994077926325988547132984693137918307623003403368013555188286317676756426824787935548432551946411979318497437620307460155591658375199712704476526484176820555812064266411126819529497856104517456248092720051098961379899735786471126952572948863028085027640166255053496497654740718535580848970047866791788903587169415204002724931183029371842738334904054955973738059856617733297622026299106840864146311581009951656426272292865697447635935595649339858393777248960468188904420024689981254723257579736865016645480391237758182551959180681058528621318768288885857187949862892289401680881907572784148602268062194034559795862145383491970416542770108201075379012776652625263451004021264949720727132570849776535576149960268730762395096772891787114631623562587335414052696064074453324589387842056218452941823870400395934550767595501067843747618948710308459913789632255727676451098560866184183089808764366721584517163084535598626733912478712661973455842034241341438769775786273827836647760117206439123116579674926985816190981083283688553157034859797690780907220999560257082457849558705007675346483600778946488070808192073421704311476114289411041534775977281243275316077203675472698252083870561637166942260419931555051371906623208267143228369485885396043498818467785852809592842747464454617066300696911238181923540617743917726933719270722586848342524650294699493093902737675134494336791910700237690465574136068522854304882447295048839297826474014948172602468883413711024373035393011594600668591695052637167555374566675864807047277244753226857745578684118008281159869921446473251253981037792979373862775081443746883051919495684457474924188037427465836580684963558341229606768091484643509678992226310337872750395896362277850781601146004318032494346451395785785358448959134913172837080533058597708255770093346367199073612535563226767643878378233141946318609185275618876961400042217689190398575763927276649800266154447149420622674074240918114474329722166412659988048841472949641818537468466137115006087404142283507326673996841934318688744680820486479612076375989373030672099691385344005048)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10142323978210382970821081371682818,231612340956619168459143141643344020678004240943400070197099282478415780161541,231609579934538047731831452920917815982760174250564390901890021321481708283917,15543241089981152024216909271105818744213853783117485501624394335093377611261273352262,28272141500726418308357572024307575657372374343210798241809822460516149392,2287990063768978781201242531985,421287737797594343249822410057721323916624955539951079948471445650,276871021986051799087098003,231605383173950818982981525412809286497659139578530519344176429267761627572372,421291152933299159529997284548375505083887212355113398062556817558,37192905966452840245399,421297179686652785019754829596846835545786196230181938387530197144,232139881090439204602030233,28272950397857911592962598386519433464349111875043293372334357846871025818,28272990846012064485105623274630230011502788895869419594618516394755926171,1263255766827695813455123735332400299157660,421297179686661764485814590664376278985398405073054704437074241693,28272963881129687156122091400077659082554893857376258162962450472605493407,3451292827882920553788910674480679392033987398083989622651896387250523,289508495234791214977235784172225860905874008480600635950319424949179466426770,2060125676673878196547737528739,3451256622162222211438309138540847443793347196704854080250274563664292,305894244352561382026783141,421300392532778584821116406077250049813189894732471679535451220419,28272990799935927545506482619244942862331557095568295082153120334196681157,127330109599730532728311930053478142668914330663593697633678597723206492901930687964555721,28272963846572283475359649073008316838864163701136808725597462972341856717,15543226264068724331796685714368222753677710436473833226591225496687461443218382957006,85080734004695224677399261939053275605,231605383173950818782065230021299399939862776209188056922366922131685441284576,231611567192600728073285500018399402038775800183916161745234682195781071677937,3451189148037892859902545138422581969451244407632842453077885942245877,3451189148037892859902545138422581969451244407632399713174930735442424,1043086267455169623246216948761526239609168550562906681601775250519698697516591855765802101247]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 60254270209832341736075548648221725613604246082861861592360084024937757527417758863258729468993603220620437891426199604739185035295059487428457121582685812002052351775420334462703377434429216603871346346078734504544142789129722864910864200159542581793460864831699610339519343560540397306592624532719700288056288461726085464614311577320854849673674760385476707669710487604539956037501568611409158210635118741249370901543520430162403586862586427143043224667558687805738825309317764375461321528411656120762404447679001820342491533179757022054625357328237247838177448336255415254525248400401232426610300040759355538160066114247149144586083886594938091560285620632595907700308465082724745690946873325338196948942371857334191109247606615540092357490096834973979611109250513969482503704410104870195353786514893262132158327055515549213533312158410021059972121749289293868523624584566256317081928325720032338619404553443452448318540645620956183964087084358459179400229717233544741512691148314699875616660662536672833553717358057006363258944468352464787995773372340710515427051670073037510961182268444224598839127580185841369115326045690099857154030960732163614047116186243001500052394712034005283042666221141821188926113672169284669423694421407784793754936140958305051037746759977657861308430842187668481130568723192035442251288097338117038518067853292200917558750949103325071001117302191259341985953665263587818134617879822949390723650452600619397227750156709975329354353750426047389029087670501941366695762839920554148386400072670270310874765658103730714470195612607672112260113487104797369553499178427491257210410814745037463654707662679698620010144403730305601760668946051454693784154868747996007750910848742607577536312547418222160086742603615917228068003989660372828433000014941409501035230126546326388696049879635908802734410931927430503940355848323577985666404458204740038853505447756672821622842435886599671048632294010900442404514511041492265798029519957351645510590420352041388191866766065736512984657539557580974612862818964379561041264783786407835270398617603362072096992368902954460566793695252079062427082765834482360339239152075386877696357337669435839209390708928281601791638821001243281294558684998526402774933247793792075199013795479154398466992440882897116956324600748691647863776819065948789654800997557944819120828947640528809634787948796735855458409352186713620725333371289031614801802906533138669092646857135149127386991268271293171336359004880351103199479174338143853083849449949547418289393823512405118661269138460481685587593569170509623949859524202430284433712906872439010675980149159012776725590273600385455492110074540918178742635176591471663891656630018914996509655169283437696244393812588971265040350842190732118188539000163302096534947991243202320626007376932232770448921247634198155086400985701563913802687184338435277576471683307752897086436285976146873802466164418492993814976334410850106368094476643036612887880851812397317540609915674828064389905448596550)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3451189148037892859902545138422581969451244407632399713199121333758526,28272869425869253196553596225077786645305612179061754277721332839389506111,421299789931011987699763077840800807879321490969897107457997482561,257528946796050270114720322,3451189148037892859906930178748483356612838640763322432526715972921923,28272990846016885912236616591812415580653761429879027321143802142838401611,549939509884731430982042440486895825726032,212686865038479994162790933477553121934,51428246052920294488199702555011812023176174144187987320384249,1043080796717332727543741936382223751336114076745052580295038661485865775464947663895125568253,421299990798267520073547585927587553589051131588699156642918738687,231611567192600728073285500018399402011548557233785475971554595380408683342759,1897361958441785164376354816150728632297071510954512508035133457727035582507297725,26528038417864523783105275586333672509363726135279086407254303923653756603254856756595134899568456425629314243013789778586623]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 46524544471617368385104290692372537429359590733156760227955816087242641261153353259962789311525380042248271325903917928978643005259352512622463531280771847815431856410101787172165328722254474497552237868574068547837472117677675398942343850973366626402272942892654437914625969102459688084439162581666183530146961600043749383830723732692354965671799294875021424164829706972924730915445436237255795707571428435530684606384377729598005882075497584510832687192773063785002607928989242918093535548708849608669024124407053050765650929628719970306221410760002034892469407311094499176416127707103269405889355823247498459401405285259242186442053668166683269891043990230308596680620393290842566047667334666502831938063892334422271285726114625764689513658662238648940024814136105840839160475578840681431728761188158713482068135122702116812074042257218483672301292193238291974913114270761803359452808062396092343078054596721813786349885845704058241882803697467634827415138004245559321910848432744007670262998796659980989422262470156985921587880261074361981365665693025995562415216422108512487243438562577815463945366701586934784436061908524998564175889606262558168008548485131161484479052557051484609586777609336002622649525253631144085768120178606662178109713633315610715736625165334835573115319912313379691430293367769423219381846011027068517579459275752926772065334618891049891327237733218894827470562455521938652920791578296924292114044199746414030252134709779248990994797066279637544399305855300385583766670427286776588089722787841027588601374325080646785637011031478448712308970580193651496333218051382435753572271557971990588065840166023068693250729085445592087111882280655946945435220677209505295795421694602257099128785561277899253071106532161315125498592649307496805635183930784769280871629161131246226716110599894831431025977654881210623402822237038871680874206844872864045908200365303063752374424033694794779065000041303629000873835901047179609696979899554821460439031112797199765438903200483275322831460968103598849726260613181802403846260804884596138537692897354915394152141194993364843844609940742338128473459049154166425715908717947911278930344179747604797890644569882955903352399751022874509045047092256885155058559129990386336112491178052946306076378513412372828489421457834456832078440716552152865325689230497611757384300116055907175807248020330645897690971415782711928936589714667860287696015188546610181565914869411067909623988623483015931111336637780396493078879464232285859677097006167209921191620126499145393367453672215500664385888568504405109110879876887616601045414971307796645987984089688219187868940689329633497593810546926142832066163698997495166251749916742391929719166575519700351328800120014994068019749990318482174628634213017370588767232205245686453993550873286391022493173433454401398404041)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1897361960871253801631579630331294139358461619579888686269700840471899622981413905,28272896385815518563633483888964770753362860990452328609808903969680141408,28272640266322180632555434552678441128249519892237583545952498771979316323,231612340633037271044452646908693098403179660908535313308844246048172120910962,1043089252669434906046739738028851278882143014339129301606002636356185094737227844438174477451,2582563900855975161186249619670850660849943802529506242516531963895765832949551214220045718655540095816878770757368720542,1897366487754734538726889209956335949916882399973084222859450830522376590732995749,28272896385815518563633483888964770753362860673533633775971423875369053521,1897366487754289646949530063937399940547146666301226987799646582368901106261831046,70000534797266182804722872416341259002707709491422010977043195589335795371615048785098130346443025845,1419779518984928581550027076808306185047336459460997405484683679011712498981077342932096622893452620636642442064119066838293921377730,8544958609025378183654333647054255242352060307390411540328146238565882580845347907178163667742159,52380618864764605713603066892561363276461834519848120177423728397256352560964926911717081274442884557211071517145634196957432514373485056374136531561983]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 451553570207739725122051292907416858792761623551240390143407464493534259357728045644805001678339638691393746096533977110146595285772023751243276790983461267561560968112576731378644352498907972906979704983177334435543011357826051521910012248198255978936371249281544461776725292974607393287251552731829801601925343147714125693816061757461852209212658632704921655706036008156640892649388709251239977746687269457589618674350776874284991170796179925832433440058216520925766718719596323650986493118556588532959259579327921167830971206485835600742062870258938224959522164894304491791537419078979953650224985595492396609294134623460122463199190852919705068594118181149595725651929740077323497693652609051021562996219682008153630187396531269093601177186939261181318357150062954305860754644949714672247695430104626138312553539200538560657310536060251853361058955772467349329425330822478717969973033522821720353671169815538320989962008657249256434749239575847243646870043475053314829433030616797829674601091059285337199904444607521893710793128511846571384766847230391252100304239337268436333103825312008977524927516333092123051052924834886801601986263198269777903702506125072395220739614827735939676953963343809328473457476189123822980116556825286689801219116375599242309793412227797104370928768653847180289214860774217807650418670311029612999274272151714119834889586613537242491751976877725392603374283442493947194444461636612173540842604964267678454186869162601256857569563337842780406496045210579203574074011782326085603813747342896013570977769619794796907521146564290920261188857015258412973712407747890157075338447486710237006393430674900200320182161595800801196069097812194744185488642603040713313796691337185281783540448790161755368597275314621098366700518374863905558961861810439452452862629951292114846743631014379796032209257734426991228980551035222903551499891157630506193223892390772570225946620847585988616795203917224881797685105169648945812840362221197002192818869366542271740080814852670283199557812735184323956659886645167239524144257940165384111201644253269980014603424341700452945211826189397280363530420928068565013428584496443224483485134309431396075479901910801751011218489922112306379096696482698761955469748072915896375761368935919643516888453477374121389498269166472757576625285938669887109924243536109636498510766033820312360992581332363792292936190376213127465410604993682830978876747368916887172235239378461332931048924044360536822878348117667682986910553163064058301135684264270282985232589318270569976056353338975416320225948230288429691386475783098909664674454541354976291711597353658806478185390633980110326181579912573923317710864412627910787758475669058319947337445681665078737020757846570145753712255213381294402888906544119856)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277847101230105600977823665526435303158819536712920116862,421287737797594343249822404592599932350204113942945351031380520689,421299990798267520073592198314996697875349585627967251809029238545,28272963879487597464666755480753878118790238518694333612598098804132458258,3451189148037892859902545138422581304837246515174463261295591193587475,421287737797594343249822404592600256938140443008994922986044927769,421299992196014202283784101930164451549806167085845459345952124699,51428197013062986645875532668649900840863519675084974981558045,6277676489913245419680647942395557389806480191328863301408,51426725805370403228738086498120108929467537739992809463557929,421287737797594343250090078889800269429966882577451530573093023534,421287737797594343249822404592599932350204114385685236393058774838,28272572866455512755955951904448615846584782199007258059078230910784548663,421299992244955284003244317000251455848412771136518486592438153018,421299188677853439892689659084271075529491722283422291376269963067,421287737871160116618842324065792675112307157294477162838085611324,28272923434626261443447036495043884110011519863596684613749374767661854528,1043057917359205851626344349663089795650499350313196052344313669418244989756830975942684848063,3451281297096620918412291004471394052997176006438028386956543475855296,1897365583128592480416753317289079561377139475113542104628078910705323383039733759]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3300004458827237893153057456984501860498398776299700818186450414750050764475541955092647057322320603180550040040445555110879348437875611513927014375877851162315565648571261392751613493165415195857902782873891834312871523925602036891210852299045591811611813972772175530126684224658714956674314870907934872428779347616042004657790286148526352727666724868885033641571282477655657691946654676130981087701363853481709365933752999157235423158058968529241446078167688002697819015517185964893646667415144605942735562535437143437641702720904690615054987969021579546854049850916622919185017948851622341568298144051693015596747075080182493478117414178452751668928049725827478828449899562017260322512213354306473027418869466154500369559728403143265399547901775591312211133345667598211398005847252807360684536464974446077271533439939921419733234812010157400734018188442655906704730872281502393503162856890700944701119227243195863548357010790736969909922688604245599285420134271673684585897285101971771729352961075024668142620575249296233308363455655061007037984529140826048176496967408538649057411117398617337543405713082934494016183499912015999593159851456978319131503177527616323445212165007790368632036991290683375548950280977396228329767756412273830569201241848395942197683112667487989099963481851888399899658532915715176829748352553535013432168173092223458052880089929793320830651780473127617299172087099990840123545316843215200827869485774325126626075145297677728273149207061719296692054628879541813089134132153570425654083955469756622147346213367479898019781390738590445906485702096873173927605507096610701913956781937239725321684124188922808941168819583712073737383551356867780570600635657186574311987779872660737487110939897511119206885010914929725183521745485779186430281090264848192272513978957250161116310991772349066799212451200448526683658168398669638617915790241937963129456087633048380501366224444704184056681028405663032957862220287986226281411582275178032274344812269119789419748317396015289695730433458131177407526145834445419321737206509989445553117482623243343097066074713422155254586453584246584270926033141314277885857017291284841598424381217512952320255511745969885295052953273965880169533161537542392325475074629778017193984719987139927150696572974347302413528501565239062299120784372190261513786753638966429463515910571733255872956169904988208179508000617893012738226181560574782370411339771988561930150146048128512053530641107537452563514674238016591851799761933462107668012909556311553910092726116198236240207951205618126257544498181111444908218275429811773668102103641065019609425640167914561657105759390769274642675013505906261848234370621002426125020666098927370870573669720511121887553573509366704781132834974121958509589227241217156267465890069116071734462505935783251916838778164279237159624701411745423819773912724649967754235389896882466557848180336743701910900437884505314840884541955522137619601295876)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277676489913379300383067199477552359554142790526466011303]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 168 s16 12288 (Replay.Compact.unpack 168 12288 42587298511135403688195475488358007001659470771695950095649245443266620097529516103983817021274855355801762890176992173779265505759436699100646777750705951255741040471396553872654766957538361249215491637643461576673064053191010796651752951328892107250554274388865852046744678581725884228251957134509555390600371724656795249141750509301872698883040471337039237406384706313254947745142097695584307525191017526234990186466915010218476222901477304783003068466448779602130839154459611882696130410458259331402641567899042464261174574776997997042733465039669880650548906963028737491507338215170256550065533959489463285690986359032938116150460973461208552734863953866214188441825987638565484588993590697057902388173224143679885959085003045937761703219666165828374292298668289283763097152690801123000477398299032938110049967893521690343833171079245656609596405426271993662858399088481084307086411425827310184420169420114408192961921845213028334542800609127420)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350746029950126180822379103135363424009061264199514062848 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12455
  rw [show get s17 12455 = 115792089237316195430350746029950126180822379103135363424009061264199514062848 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430350746029950126180822379103135363424009061264199514062848 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=60 ∨ i=113 ∨ i=120 ∨ i=126 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350746029950126180822379103135363424009061264199514062848 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350746029950126180822379103135363424009061264199514062848 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350746029950126180822379103135363424009061264199514062848 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=60 ∨ i.val=113 ∨ i.val=120 ∨ i.val=126 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
