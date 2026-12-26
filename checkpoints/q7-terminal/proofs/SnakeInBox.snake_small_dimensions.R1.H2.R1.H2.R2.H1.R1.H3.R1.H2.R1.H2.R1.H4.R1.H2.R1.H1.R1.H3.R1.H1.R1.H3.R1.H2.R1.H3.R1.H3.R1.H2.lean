import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 37933755179011)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 90719172731011) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (leaf 1187857) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 14844816416771)) (.fork (leaf 98416425328771) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 99516071190675) (leaf 99516339626131))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 87421443301523) (leaf 100615582834835))))) (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782210711)))) (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507017) (leaf 6789122479188201341064))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (leaf 85232590831888008332066826) (.fork (leaf 87421711769747) (leaf 120407194837147))) (.fork (.fork (leaf 120407194820755) (leaf 1286173)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 105014166282395) (leaf 122608365609119))) (.fork (leaf 122606218043535) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 53330676293663)) (.fork (leaf 35736342700049) (leaf 53328528744465))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357631641))) (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 123705863954585)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123705863938201) (leaf 1335331))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 8338730055520019054755))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043))) (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 8412526040113556504708) (leaf 100616656707747))) (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005338427555) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 101716168335497))))) (.fork (.fork (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128105521160329))) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 129204361715875) (leaf 6862972516324592599178))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 1417261))) (.fork (leaf 59926403964965) (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 1433647) (leaf 131403519221931)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 26941189365777)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 132503030800529))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1466419) (.fork (leaf 63225878454323) (leaf 63225475784739))) (.fork (leaf 63225475784723) (.fork (leaf 133602945179827) (leaf 133602810945699)))) (.fork (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036))) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614182553) (leaf 94905178115550791936065562))) (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 35738356244511)))) (.fork (.fork (leaf 34638576082975) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 9371810785588751483038) (leaf 35738356162593))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862583857) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (leaf 55531042054213) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 128107668906183))))) (.fork (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 74))) (.fork (leaf 202) (.fork (leaf 6107521035) (leaf 7181262859)))) (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132458688581) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 130305886871749)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145))) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 8265082710607389065360)) (.fork (leaf 63228026200147) (leaf 133605092925651))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (leaf 133605092909203) (.fork (leaf 51133264076869) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865689) (leaf 66526963769369))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)))) (.fork (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 121510733455517) (leaf 139103053766813))))) (.fork (.fork (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 9298167940976811344076) (leaf 1826911))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612319))) (.fork (leaf 140202699579551) (.fork (leaf 8265145767599913156766) (leaf 1843297)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005126304) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 1876069))) (.fork (leaf 59930430971973) (.fork (leaf 59930430971941) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464))) (.fork (.fork (leaf 132506789404901) (leaf 128108608659625)) (.fork (leaf 136905372803303) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411765419))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 139104127639781) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))) (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (leaf 132507192107185) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896979))) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))))) (.fork (.fork (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 66528440295513)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 68727732068459)))) (.fork (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (leaf 9408965512754617893054) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))))) (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935))) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3277077))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3244315))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277083) (.fork (leaf 3375405) (leaf 3440941))) (.fork (leaf 3457325) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3440955) (leaf 3506491))))) (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3375425) (leaf 3408193))) (.fork (leaf 3440961) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3178845))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3408225))))) (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297))) (.fork (leaf 3457381) (.fork (leaf 3178857) (leaf 3228009)))) (.fork (.fork (leaf 3309929) (.fork (leaf 3285391) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3383707) (leaf 67))))) (.fork (.fork (.fork (leaf 195) (.fork (leaf 1138695) (leaf 1105931))) (.fork (leaf 9663807495) (.fork (leaf 10200743943) (leaf 10201653272)))) (.fork (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 12885426183))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12886007872) (.fork (leaf 1105999) (leaf 14227767303))) (.fork (leaf 15033171975) (.fork (leaf 15301640199) (leaf 15301927012)))) (.fork (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))))) (.fork (.fork (.fork (leaf 17046757502) (.fork (leaf 9663807499) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 1138767))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 105562780467216) (leaf 9664323600)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 105563317338136))) (.fork (leaf 10201194520) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 95668115193886) (leaf 98966650126366))))) (.fork (.fork (.fork (leaf 105563719991326) (.fork (leaf 10603847710) (leaf 116558836432926))) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166)))) (.fork (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 139649654702126) (.fork (leaf 105565196386356) (leaf 12080242740))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336)))) (.fork (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (leaf 14227767375))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033172047) (.fork (leaf 16107044943) (leaf 16107823216))) (.fork (leaf 16643981391) (.fork (leaf 16912449615) (leaf 17046683727)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [1, 4] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 0 [4, 8] (by decide)),⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.sepC 7 (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 31 0 [30, 23, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [44, 4] (by decide)),(m.upC 36 0 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨(m.upC 49 0 [51, 53, 33] (by decide)),⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.sepC 50 (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 2 (by decide))⟩⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨(m.pairC 2 0 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,9395605509,36243148806,37316890631,39464374280,39464439817,43759407114,39464570891,43759538188,43759800333,151735020720143,362875617185809,433244361363474,362876690927635,59379265671189,393665701318678,464034445496343,367281180872728,376077273894937,376077810765850,19596021787,23354118172,27649085469,57720213536,62015180833,53959954466,62015639589,57718050854,230917039886377,230919187501098,230921334984747,230917037920300,459649822396461,477242008440878,512426380529711,512430675628080,477242006474801,512426378563634,24427991091,28722958388,398961164933269543421546550,63089053751,55033827384,63086891065,34536232497912903700539,204530908565564,204529834561597,459650896138302,486040249208895,521224621297728,459650894303297,521223547293762,521227842523203,521223545458756,21745864774,25503961160,477245766996045,490440443531342,477245765029967,490439904563280,204533591281745,208931637792850,490441517404243,490440978436180,525629111111765,512434432610390,525630184984663,521231599505496,525629646016601,33021399131,33021464669,31946543198,31945494623,33020809312,33020285025,33019236450,26577834083,22281818212,66311589989,67385331814,65774129255,65773604968,65772556393,67385397354,66311000171,66310475884,67384741998,67384217711,67383169136,60941766769,60940718194,56645750899,274910391472244,266113224183925,266113223659638,266113222611063,274909317206136,274909316681849,274909315633274,257312835670139,257312834621564,257308539654269,556419732115582,547622564827263,547622564302976,547622563254401,556418657849474,556418657325187,556418656276612,538822176313477,538822175264902,538817880297607,266113761120392,266113760596105,560817778692234,547623101763723,547623101239436,547623100190861,560817241297038,560817240772751,560817239724176,543220758712465,543216463745170,274910928015507,274910927491220,274910926442645,560818852565142,556420268658839,556420268134552,560818315169945,560818314645658,3723878398533908715133967536284,295012731564574974149791905,2416686261896018120986900336802,309522645737434884140306595,23909610725211147210920,2416152746,6174249131,36780085421,38390698159,40538181809,44833149107,3490025653,7248122039,11543089337,37853958331,38390829245,41612054719,45907022017,129756600832194,116561923903683,116561923379396,402469848453317,398071264547014,398071264022727,402469311058120,402469310533833,391706724319651455163306186,31289353326164871090379,33650536567599693697228,394124871286943072905269453,33945864629959086248142,200133935993039,472847183614160,481643276636369,468448598134994,481643813507283,472846644646100,508035851194581,516831944216790,503637265715415,516832481087704,508035312226521,110874169563,3050428136091370625695794991324,37635807919851809476830,2079954478262363281442927644897,111947714786,114094936291,494455678061052546466844901,2297839181240535331792960917734,295012731600610359648588008,2060145022143449308805405741289,2436553755900015486631912181995,113021456620,82956423405,116243075310,2416744296976998214624686018800,291385511383846930658562290,36750364204313750999284,20771653705709708026163038458679541,278084965896596592349352183,2416750342639168027681126224123,102286266620,113023684861,102284235006,297423793991242605182685440,308311653576219430940381442,28042366043830084112644,229723062631056051436032261,478750269027835068952154376,484784271504135513069195530,102285480204,2535609512110016986025940717839,295004909280271238586568977,308304126367774272855937299,2525627403204806843238224007444,162185370026511246986551563982979010837,113022505238,27747218134252147839256,2535609513438380717716632736025,37783417958417406103835,2466236504464184582819367489821,470287788290532664729211167,20771653705709708188292620749050147,67797605706495997883648211980384342311,309522645683378482124132648,2535602259293131225968621687081,309522645683402684265074987,1881890119114936044387171766572,27009186215327559356717,309521760077484981921517874,170161387157184808187556202357419348280,111948763450,301056475002715806500065596,309522645611327497235796287,309522645665357482517565760,20771653702081897369456455469699400,3050424501049752422387882791241,37783526058004213338443,111950074188,102284038477,309522645737421677652578638,2535602259293131203978389131599,2357267556681259363553881133392,1881880445346907620353327534417,2515715418195150098764623778133,2218609808767253543252852674902,2079960525695456527984223686999,2109671086638305654581802668376,2377066133794935306396789117275,1733320387077744279796490441055,297430878405763610013012320,2466237713242430244858865783138,2357267557714277038278685790565,2535609513438380695726400180582,2535609513438380695724521132391,2436495720376259463441191571816,2466273982050450724810612576617,308303240906033336071000426,37634654943360616010092,2535609513438380711117683921261,309522645683349892941975918,309521760131528172617109872,295011697718145550341771633,2495908377567178661045159596403,301056916859763688808911220,3763492480381408740881655828853,304684728327017044555895159,307104350853677382780359033,3050406367162458202950262493563,309522645611314291016175996,37193104116044647141761,2476152119350389026202514788738,24989077542822864908519858592584071,70456386216624323759461067773664432523,372358007887384040822149517,2535602259293131199580342620558,115170382223,2436495720376259463445487063440,59818018515166774244110451217749119380,30506011840789780536677421177147798,479948568225676996370370968,301058541254246842370396571,297423793991242607867564445,479958604479581744309408160,70457359891139638563532955323616924067,115168022948,3733781910583005487027845075365,116242682278,3773381483992360453135567294887,308312981777792938081489320,227305210955793596409876905,276871759909884336914338219,3723878398533908688737902825901,116242878894,115169989039,3773381488715303467134850044337,696981374102783336583550534367036677165490,5709671416650001142840271284790201343992959412,3060318349957280364977865232821,631635856185396853927771860908292044886454,24989077542822864962569651996103095,301050571432061101766021567,2050260845823033747600897315264,3763492480381300654490599133633,36749337333016075899332,113020539333,2535602258997712979467032629702,1822468994867658184605565194695,2357267557714277040480393302472,2436488466673677744486849548745,372366714822651027402133962,2466199027616526871086307971532,30506011840787714231125196656087502,2535607095586795566837647446479,736404282990469274657869385835010789639448973335695826,34831632655246777520596,3050424501049698372594478256598,2466271563903663596975080739287,287123632921345234632269049637967237594,680645824944624516937202231289189549871587,2436545287220325404174139560420,489630011036498777707057638,32470161148251430588904,454574999821002989960434154,114096771563,2436495720376259463439580762604,23909826915584906826222,28337117550869238256112,33649779844097590301170,35420667275173707649524,36601258895891119215094,23909718829193849737720,34684040540910610682362,257528946796050265823351295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21336604711780447775929362343270817344314253496871374281334927529189081609664057804653132082931903625777772786535048142853937049251706674249346910325596151551361203538037018134999025154409170657353804918240174688126467297136128629326206477980318787924543136277877096610891742264060348886842590881640638770611168198930563174511848804277673413582968744131071538714651546709919020597411543079586241629382928612563995081720926762355725398594198380296521752344762331887686339796343101176984583157389210352319072068835257023786633641606300429484434835299166751741655042195314608510068961481547740308657640178397183850303389785004082163992115668248144242318340736617970377926421564279731500542085859087247689802493673410564705115101089649586587157661668588854026139539138213093918316445358823305649302977669221413874688085252137629025547119704302393662795605722843432991478271280661812142317480343607838538933181082087629341072052917093477346014153959538911978317479010338536017891007601694928657400343517256007682541390411456959974233022907886438771157278848212676474978146181069614571865909319357241061500352654501288040657015370095534787000939230196835949840376253782658585446453597896017340078218546303558668660296305464107050407623370191257737207061938129924965101015403607606356015059053720912299391515370711746057119621609537744926196445895898923385101789812302806296245048869812553082581852260690906226145989782881705258107995697638013179713402277877740502171080143428344449889561724925718694111542876660290680608637338737434202842194633406114955065538493149744695024753866223198967726010691673795032290137229748750544252216133000377288631109417162678934463902630871297988235149979587975147304568289011493034537277598147791510352115234119044299759984317802017703742696715622414859331142237163335834640310907056872402870422702396594398474751914799914716420630079371311302194969069885354482412041407175716406486684007829131311362681294260656072164984147295838469803839682707238530319666098211034910024997621527192562085318371183690886887408745814807363732160983099991364838171544741389142641162678173162103568313258667400820051888766812873862946027885478978977898831513698231029373223857466498051541528155093059971951400375394986401218121142650807570287295090788776535620828918817455306041219549489979551194118225623056287105760900261651004032113920077424535789293157667413345794154045821851217484307061433757783521204908841859280375652208105409361015333071020531555400009080049280695768897275162066883306451450877310122792765551168905677929899901141661738997069691695035517227817312094130068164022048095546466973336572442142835678316387603468873242600270413795393219028859183136018014063034242102450152441382324514745673352542606314855529268224720949457572413500250622245203559770520522977526819584351095941997552309886806854512010935251705551313400802898670995139980008501956115701684264291960203380124005013604170786360571246653167356879916862243863476809134726063807225396674400805346422996111771644954802551901019724815422180894264138631132365247526168593719506113875340671861949498349970509913775215243638101425730527116818594171355218702276581104069980049485756246157232568617095174141675805747767056868926950220369407156823128355508994086269573756570918709152560203127207366618508586839318927851990259058351373421101771923161245861203456676760754221399930702916959420652618121066495660431405573995183992155238432907888025351379682887370749369281972313799474053029515748653871664805633575152775118925133482386423797989179967197649310745596721915612717389892551461788900054685469348172164259887924881460244986130521166038676047959627267774111438675390769955877717687433354117727887864792298473398659709791769736038131637545806304513536550988588666607238032560372121462003456215201440944761229437432506912649840932881284911811686309183974485799384333156256592417585621365460507192439719717618772869553639902236618916520723812190017987115285398356645691893123407157894345083820827884886483451958180265933909686060921334516185633508531100027186502738329200544850765895322785085979085926309572664850576211869604630334176530955515020595096503667679276306275251338513639122399257545083315988087345950324018234895127305474942743607428545249282)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32321614270791040504321,256314707179050564649095682,297431911243254763545629187,37191554706249824997893,34240472037204135481863,3773395996563116707419159269896,32026394321216353145354,37486702611429177889292,470287197922664710911758862,459410703171527897864081936,33060384698677232177682,11107023492215335623817858169823407177524417043,1355849125698327655628434141080657334211093,1388516232922737748120918103394107082510870,1252381353892431911623665347604905172242967,766338759793895206487637683752792063718593339846398490,9991871888774186185071322393287082469425517083,10259524393280396397669268747736809511948489244,766338759793895212468514548449434124067821205522846237,93547211872565015590727970894528501418374452843038,1312283679272291975698505408421015112749601,11107023492217039435373175061344244782637879843,3763492480381408751883483222565,27451890065298370400808,34535655962384952005161,309522645737445879256584747,36750039967126250623532,31436639013189729227309,406215605132538870822867502,340930363327552033328271919,423142632894712303955415600,2505817944724565500779637281330,297422908529495076428681779,308303240906033340366492212,279289906697023172663087669,88065822441896520559030494971296405649170072703553,3723878398533908715125376586306,35049271596843900279592537636475459,696981374102595161235098419262847787504196,493256788495342665231176261,493257378863210619048628806,106580709959,484794307758040261008233033,1274162084155882096775494091064995542307403,1274162084155882096775493838863416409559628,1274162084155882096775494379295371694019149,1274162084155882096775493460453294495601230,1274162084155882096775493982978604485415503,1274162084155882096775494019007401504379472,1274162084155882096775789635286942103736913,1274162084155882096775493460453294495470162,1274162084155882096775493460488479943004755,10437935793404986136784849217317921968985412180,10437935793404986136790895469729473601300009557,11330052722937712437996920376218130271881237079,10437968469817780162181337505122769965223350873,1306839826340192259525625032267049172046426,11240849742143589945430777503091508028838351451,1274162084155882096775493460455494594171484,10437935793404986136784848331874206430926738013,30255578934535570723422,34682797512225863111263,127620736042598663289540836628207866466,127620735993067761468074528455851348581,37783417951811477475943,1198451700629332496592531133035,19797969280834683930489893802906222,2416677798529620899475105157744,295012731564541987458781809,10259431822518969641258484630911709577203257970,8564482618662651940897299614681398775303836278,1733320387077744306186111586936,291385954105665107338072697,93181167342861055375296770012098281382287731692154,308303093296032159240262270,2436534410725430145565474787969,2416735833167861145145346495108,2525695107773648276458404778629,2416739461273719756116578144902,308312981777792936201654919,3763492480381300689674971222664,249913038346299138246847887147439755915,167502525477800362327216208234809528974,700479475726470848234834266314071779672908176226620048,460619628919076135833965201,27156778182317086839446,2773168248785530329362929947290,2436525944407211570107343934107,2416739461273719729718365950620,2436488466673677744489534296733,34978377824552296485534,11107023497534275937066496979686256179779834528,290175256731989884867220131,85080734133484513781951772922246632117,277154422952952319775224271699651990201,30830530399283615123716574652306112,24989077562165678022353925388538561,85080734083966908521169726188792746691,279289906678997778231399110,70160241644751551924240773356757982076117163053769,1045469070147845128655262156537439247274700,3921925832277013384419533460174,36306615475246240862928,82955768529,37783490024808610927315,95841587924,26043881727984345999176293940335323,317309547632615659758158690172641915485339541842367200,2268127411667122595333709861601,26043881727981984815934859117728487,2436553755900015493231129432820,84046380663459572904905529839577409210221187666677,2297837972314715717163786212094,159526183382859106899611762777817355008,3451286244458424392660701286914878288863740881547786238698467675181829,766335836523033379041039616713981632213593753793696518,1165259762715574914640992497996857970889479,27585275530803593029029814809531147,2436495720228595432264582238988,28337495925805704811289,6277865076971635074420435905174485952444755543329758614355,85080409585200949090504828480282989404,3451287888354842028455687096371413726208428012803274728303415123743639,309522645467177110828192665,652582412157290731860732307721776893698684829399094187,36455018197933184127917,170161630486608799879138127471799374770,164175885308817190349705072492779770804,34831632655242214118326,2436495720228595419067758449591,3451291179967686512842127549875574091304749197910104136102500942844857,766340951778764047170463297989301967826010111792223171,19960198830173565211160217058776006,277154422952952319775224271699652514760,27009258248725089686476,682521271413655184528451786728646700445035460019262417,46773628245200133081332573028149188591119479116771,15543159564207814848762217360545965248266385004495975538478085055288704624724004082682,19311062657428357257328349210711035,10170000129434274418416911706414044292016182268,11330019996008899442169999116766299943628870653,4697631728343344307942140538244792184233540807411396383161418015919509390216157988690493792325779398967333887]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4384844740357175567906479051061501892268478454125661840706283462635411515997342985287482282407409682203360513149080458831545271066578084362126511194356219568835660976767672911643919028767704324000032434043993992389819770020934851288516495320003694598184969284195977737911564432011416047287297170946211620405240877814215902700740386934847788411740638875914914929457523166317157003391827708650182489272197969011451605265628099613818064256269834998221453947899025425998043688757400790974687147357733821749419439294063680090833010507210774706458843705159358008666866665224136258805366274680209064121487186875268635978821698999348560888308186655698463097846068734402491857207183910111907562874420454769212109265672519359256720534198206605011412667815497443532273047030755682392664677934854414353036402618057349912957315706613252147163384785067124020170364468085578477199682564073551798800509193338228803776247556301579379633162137983681756074889810165432757075884029343809659189631755079034025187239943637884712909650610491155306177397245147140542736585413997980433904375421690830802705060446195790096633712447509771215517810193918482314119687000834119252027386320647276180662954689542259994937652874454797969951392848858466042937495290996878822985141106260147866887967438891085823585549773969351066110623292079800603071111446205649976753762029149760541984020332583482866135207702934272861689930333137135543242308730169485531788722601452010880283019708678086130737690399115565299723356000345501438806016304220185797754472341860426525001286909245860572656856944780509224850747670249417084695011712701067666613236044673807611714332828686991957741703160523334716981016680106272173522975890599721958479434454033901788147718577489857260316021545514071905541446214663004688976188676522579244799875460533179140368429250624647498779532201462607633212836746458718996421128185310080320297958165351556778241749150299690620574175566017341563799097273005331443614910887153532727770100097722098628447216637164509682236831703539182260931601690881448145642342580958077566983849796177443793225995723950693925492336771382707025321100192325730349540585473666154522531013134488930126589981833161433442441393536073115212737846870253111447839247092340167224401104476729734425587273947656576849707303154056921756141920198651010525758053812109802247244900278879586298037741544540167535996768598507664330866680582382099573737434138203712119247709695642932384165370196614872328514604067416686243876476567391202784196616643600522101556134906086569590879922575244485853615968207080717928580152624519133303963443581440181325643316210444854176201969249355714935391319852340001462858133807007819012169680242915005811914959196342070767395293924349762638125078695139678586234546246772073869140271026751782137181998024744050814887896583221325227116668208916726884295794988708759840499773970647096548140648323594661594377930298438515134440754944449476028537162888365984447006177509834327969804009366051841060484498513867254723459193205233778631546929479092292390604133102079528079350542163090287617107598133702543788363683217965574399822879860917893227740965771803420808006594436140034086896804449933329886835367063832800545857305792122046161692500197069782007091100383061888648110553936802894007275980484414241812135737911497915399069725856992192858471447231759050814955868388503542127141203236517599901393396386989323864017839743947686855095810819627829823639572859711617050074232882764003043790029546)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [89892744090035258442268313116891859802769510470707,230931840426270136929817654,28189921929233952085065,297428959638095568348845142,2357267556533577324573147829336,25962752021863400093072131648689241,2535592586705766480249178592522,170160494612241415298551199362852590861,309522645467170511610942814,25962752060549764262578406019339615,25962752060549764262578405214033248,696981374102832883206426034821534257517921,421299791058940677301719616256276089625052247656649747107350484388,27156489905753658496423,680641837260320210849177688211651086849450,168822178809387606603971444087015478700,696981374102783355926363648201103472465325,85080734113695610434880810926968804783,259947093583189105867265457,276876482852898333780481458,362693684952231313743910324,3050424501049752422387882268086,290175845820747581702444471,19311171596153290128352630305920442,694490240856941161412366527576178837666700358145906109,229723062631075845329589694,301050571432054504695731647,2515686400138556622119386912194,36602375944750834128327,8564482622650335928252047233392819956145067464,2436487257009826217531498337738,766338759793944191196440186109296456704020131016971725,3050424501049698372593137063375,93547211888898569202942923078936404846556869400020,3050424501049698372587767829975,18243686561005654557808087485114705637470836188,3423140386208716254,309521759915285021760067040,11285451234533519540581637907686471861679265250,3763488853161210035830299432420,10259567952081818269362423805494174898840245733,11107083392547522616460486205187305045090997735,11107039825768947828864104411804563902398567912,2535592586410672580881959851497,11374746760833006564238058046561877125852239338,257528946742000473762338284,309520579431856254428026350,2227012519653604516969650643044061765899759,309521760167585557207356912,2387036148129485328603557598705,309521760167618555438470642,3050435381382074904257051629043,2466267935355065087440246281717,301058097721653175725037046,20771713137714582828477245588116984,28558900518836120726619945607927289,742372687848559667319248582046866964832445097647576571,8564482615339013974641465781177016109972166141,308303093296051953671116286,2535609513438380704522493203967]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9056349803069947255364506596836955397209929891415876965897909183565826565722624976776201874921221946840885112549016890392215678978222972363731543732484680271135924808199153747304362416341022854663832684570969113444097451824304227799630074461893373361640432264262397656783007583641580430637281132211284875156158572358724093152567943820346129985812257963411659005930558495961740158476850556287190724062461070180128803938116654605177065296917538153895415997553848171341594629431351585909175497778164597795062126682924286247366271317367642133086696852079021444216280284648466423147677613881433646601984108432190224187432508526800570895007630801555817527357430240529416353791373347698497631240062332749547493550554924469777061865366018768042267546855032224995869402369117466837605217684452001233758232032961463226750989400319050122311112073876066408701234087390726801946166966758032207954686056214460416978068022032177214352629410051214424892508921452710082865955546408552037260389211892844107870724452768193549159621542470142331806696986626078580473206722212146899353241186475231316577879582588006415656726716865895103283725487731200049436119525845181423699406387909520964217641851641722935445456489970686093005181405205913068792481215810527265099635645563311689106750077739961222977157505310373497258204010541182002641134155273182482443945621557057313088780766379983783673258168719440576269871273863789961844386912680704599221434296093948207635928339021558673434159068152550885699600933496172153072072229367374869839456509409160063878298431454288473362293067494634338647715253486309235478496153596333990536589979298803811618442788172409697258575646776754121491413376159760284276187955505183620914755958232110243563012935087834713515484925625913289875014738259214012704980566934049425045765922817126163504989140447498116197276223814705313960051711017460975801347027434585373359081197158528816708100645051927044092301313254840089453762001062443337485682306563608843232839878682743675328985599198786301928197445952643439858049811313282670554607057196034208424546148112520250671919452465354535488282474116498102280687870725049897692146375451512815355938893051375041908295081434060604780172122397932293005979635379352929329731345800967568534120173692638165173957024602986692621195485766715403901485795780017086599669988856440524236988269238375147108834615101055186042431927164320554243369451823290488149356656018964123641233343882162382002111121134163628649214246615817531348214367579651892396457838122469341004055594926726779032169604208689041161947727959486116283023206202758906839306678321599050661266634435523732755172561133650718203345780583708179191867755037108626816666260290580784868106202644117294692605207472116936128288586333205639682296352439746535772008508369043846707910518430632251487169570963685823457607654566438662713666152591260321418988778460279357892093765918714243354406689714854736704089880486726016669702425485717775820934609571451503194599607989086898324244243914937584234645987836850550859596823329045914836304154437)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416735833167915194939288622592,2535602259293131206177143952898,309521760131583148199024132,3050406367162404153156858975749,745385576194891393379027849465830998804398222876710407,3050387024349290319090063021576,2535602259293131225964594632201,36306507388855183971851,301058097577522590191425036,2436557382677474330519436203533,2436557382677474330521583982094,93547211888876636291965444202543097575307741074970,11419337388778886256188615375722538809929078299,92816639438085741459122501814460140418303073818143,766338759883163527477085861200561965083041551043368482,11419337388781563623404907547423725883104269860,2228552017807249618943145874982,362686601186334227162306088,1355839822238172099021817358172281443817002,90989004122504626246613790841768865290162752296494,35049241881443712377145271124760111,51428123614926780706115255716570390147932534896822907903514163,170161387176995477069626962895728023095,282916093842033505268504120,295005647204103770776639033,5709671412661667999505739748164389141750781501,227304768017763046341252675,3723878398533872664338930374213,3763492480380868238557358757446,11285489356794548111716262124137076394343372360,19959713518990767974763075358463562,1383071049058662320987088582429912394995278,168829075720086956578601268849766405714,205376111180557190199366586613709805150,81853547887129930875219642709465898562784730420842,409780054101392363918140778605165396654095061100151016049770075757,243021246520722781740602996,28189921856644709291637,1822468997524277513199124158071,37634654943364911502976,577188687043804881214510415249475293615745,1677071026150362796250154724210372737013378,299849023337181873363261059,924931777783629687219590047155542843048823326352021142,227305210955804592599897752,227305210955813388692919966,37192960029470452225696,3050406367162404153155515979425,83084944741267384262372136243547477671,37635663597914204378793,304682366351142062699189931,37193104116061560673968,307104351286161486280332978,127620736092116261023474726185578665652,37783417958408547636919,2446390774371855366674133653177,8564482615339013885503738323531563171361691322,89893100950985018878916558183750147573903072794299,3763492480381030368143943833276,276876482798848542256010941,295004614078322860752017086,297430878387744801109087935,276871021877967608932832960,291385954105702490733385411,3763492480381156468933510469317,279289021235282238562309831,93547211872557040222763167337457000847470313182924,302264662988605082016061133,454574999820965605759784654,411053227052551430178739921,10385831779219303918541490603071186,2337507670653596717376547755731,3367343204443599790203704841940,700480572031197364804070399472043953349599864482010837,33832327020622881016240913838642902,10385792185693475230774514389128919,20608176124192823071773857920718552,236630168396478300087043061359214991066,59819560017913150879960194246011721437,2535607095586705494857716995812,2535609513881102575485661976367,1881890118967272017599482238768,5738336835116923837276244249511511129037143226026112685879,2228535090779487476296339363640,212794558696989149895104314,280504588657422124186736443,673530114857545624993230179181701688531937157073082172,1350389322679107626046644106750268573062980,28336937351888429029190,296213834703536110908839752,1268716900697504379318778367260902551295819,253901135869125508853241678,2525695107773648283055474546511,2525695110135119790055116445520,290165958942384804478850898,2535609513438380704520614156118,696981374102704069735262414358925120706392,308308849382854663074551641,309522645611292308568741722,309522645737445878182713181,160191284663678515975019082395018631007,3050424501049752422387882268512,36601799402618561009507,307103760557867024074708837,290175255597014609049982822,23319422911065019684712,5100719912701053546595596910619132427849058320536221620073,308312981777786339131889514,2535609513290770771524779251564,24339961183164980852353369560455022,93547211899800232610372910610557284696220776634225,766338758812575289514324392496339060142661748440012663,309521760077484977357625208,2535609513438380717723344639865,766338759793895212470380609361132592011161946185111425,11107039809152867576145550587065071288046163844,297422760703314519340652422,93547211888890593834968213583698982004195187333002,1822452069906255648387078723468,225993748123297664182642430146966755213,1355845140529606680952472286009100484777896,279289021235262444668557247,2535609513438434796092506740677,11419337378145062289909282341347428848686176198,2505817944576991548189960869831,3109856503267827194048520460232,301050276284162521898817484,1045469069255250718443951995029902890211277,6277865081356719887456074517022372056492244667675612911572,85080734143383198392956350007671035861,8564482623315761291853293436642976770686293974,2109671086638305661178872436695,6106198621187066287782136183819714122833423454238516025309,6106036990067016718885049885635358923635254162619092539361,637612250707709785505335375301295702187261026090981348,20771693296814880557013023475472359,309521760077504764539869161,6277847119135150962436042085854560756225404136625449310191,766340218976015456022606081538919934707611820081125368,383169562584679484884634199253698889140977209279584255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1918811282332629803432713498340064532276024932944187718122978229232985293492358401493884777560345845208075062428255527694651520349057025705054522938668491681731582663917703078247721612236384473846193057765738491891206067945267878774488107753281606906476170030831659210297784738457146130463192836363345900478511432146404804181808135533835299238908597469906313271866584793426906886326010476693017800158307189949760840705405511150742659020804971924310209696787585086013568449923691164555554628471058005922932050988640944001037919402882253314033916069443630554073521473363613793875578089750311381379133876023137424873934370726568109295055158398266160378075793488986816691554704422882999118589384067088740584096307674459777657769620840374302297667669484033924088701331488711613450176029475689666712673606971526700475887230346994982439829547254017068364495704414972567812431441870706221836767214251240730959852769144461319796735952024577084128468047853794625148116907977576640196642382984528627433798345909469150891657912398210282555289639240189339898268772486393519992387056455012031807004833807118444892770644240098981913256242582699441121363230845947165438768319761175538452954840643036795830187327728342508401144464458523601577850406522785620142149490171230145099652656201467451583871138105404457946717917476618331018494019954506104588450468009806580070698929027621359196884457942490098266933013277744676935981288803044198908523111943147504724879106360822543714629022135588001848247376970370483473019697910080663004380833730769673034290329336298853017080959680857614866228940433144955932790863772786589827276917034843679518475236383677448650355477015930526520426931713766676023170205220073796500604214193092503529475159252210760380918620772456092360091995184281606961922495266208296423901751341858466432121418903398737563576590723779659331208511960840837600331247657338538378396870608626105296458294942702154813523057071828702050776881296903480971966128551369722153407761308474718151932688233058156238747491618054136702832066599414095805304523324658099109244190207792383140628971235651232056271650667920230349275111224563637804350645753095918016028004852481626004706890377380220204759567284895961169252507439342336998430341295898506776579670828860071215328365658838945360466759956668944677094024768907016726617495073173853588000098049436349968348292148368529643075805271971171887486592899363218789713588345961350282468539826244827097989224316336110759298347899463637633051180248761486651529918499274514152199362340816956780427090589796623250344227573177362186723006340359285781584752254254611589668659551004281227980313924463659569972048007236111975282655546839008922524021348011656924009847809416708026119283354946510262050669445018629766861922114900162315292886463570709504318443717636743561815423907115738344371553857666371957380344742963434509417647802823181680173520120030692269436589037562450069995391892790046419585818384806879575859000210211590090736277925754748299233078377854450064796720710539326694076035134950299397915172542163324826929914403811082576049297632836580917158223507943766139487583369525093372656737412932310300868262196991354973093920916573610559138469359093476770847081065855276599771948948826894680221071513230583967618675104411744324873956517494142885075022402623779186851724295064178249436464072144817145502144611887400420148979118700678933926842817675188610800401646065197459275072084911090043217973854463460074191590788915709097453775955613655286199077834074)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309521760167611957567559861,309522645521213707139389622,3763492480380958365525756188869,3763488853161210035821708482758,4278471909355921905637561997518,309522350535468915193944272,2535602259293131190792571590978,309522350427345129734838602,6277676489913379300383067199477542680768888244009246759297,90988870252699221182110801323175596131018241579397,301050571432061099081243014,745365843201786133906213923001520470921564608924588423,301049538324314381729175944,51025800463923854262217240973459769107342808109116460842359177,1393966071762413243682193445886827522005387,3723878398533872686337485445517,2535609513881102575481635445134,15542922378581501290056842746357302947411150671820414627644361872815445997214391998865,45058051340996838297233988814082844726929172599430909332795997742945442198,43732916042413050050046515688525655840058559676774195114204793091975977367,45168479282545487317832944907879277134164901471405223835986695063246870936,43843343983961699070645471782322088247294288548748509617395490412277406105,43732916042413050050046515688525655840058803174642669796346625379563641242,24832019504028528838484380709615547229824692529325655322711954412958848054993747122587,15542774161088553840314512694773017973466688846145699140325913976417676871131556092316,24832019504028528838484380709615547229824692529350910898030690205898673355341120608670,15542774161088553840314512694773017973467224129371325681183468660809872807355878676895,227304768017763045266856352,308303093241988962637879713,70160241639307034053367082050392436715378470295973,2525685431496448285460955175335,14848506667860637198618251117599147,2525695102903041231291102730668,2109703727635435256167126374830,164842446616102005132628977885848902065,2416686261453242200233012402610,19878583880573357099700322149079480,2436557382677474330519436302777,2228553225847157128277437028795,19960198792695831695346800077248956,2466271563903627561578576091581,2386991416988733892787251747263,4040782583748739252703300098497,2535592586410618531096072559042,309522645683327902709422531,2535609513881012426525422098884,309522645737393088470424005,2535592584787124941610959247814,27156904261108635736520,31879288760580645820874,11419370059213399486089568126671996460541516239,309522645611279106643565008,15542774161088553840314512694773017965427225502572390864770534734428503084691622074834,297428959638095574791592406,308312833789489389597858263,37635645818847963879901,1881890118967272017603240434144,4708395067928367215704531543521779601122562913350398613995,766340952269140852177714543984373739914176878004247024,304685908125993219816987122,304685907621590061551491572,304675872592813963555412470,766340952269320527250191962805256975255131047296080378,163510622254010374931683968393425197563,15542774161088553840314512694773017967619477958568745242076064401944970740183632845309,6106036990067061363936242940983096197406358332222176336382,36749301304219057396223]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 95919049667420304115077897887482775832096864515524181173451002291484669010484357121050248893251908258174745406320042722431524824375717540554138537086469893616170051194179889059683743875092213706182123580886246980086561820352656943300586768267492710553120550358880323879125526665812984744239266335262942558646088949165584695061189463378620963380444583350747125235669562269151568838688688816150836613611712696525740152192878260957367627519063061745884169449165850867500381808632111202635575058801392713744221348491390545599577469598247014360973795982119781462797045002211593512688570475601049305113519666159812891014533271774467722752506813595094067341459277961260666572169002182230423961011704263140487497014463078108044411122675865199291344633901587544769679020994104037078220858079450984085359019403282937159825087647200268140428474932894643273417154075411194623223310677640655560787224334271710247593936327022497789834007622737145321893432177390349918817035438157308781432860040949588438289738329333760981459089200915379040734969210274513782020469141253799755256547329231880190859047233950858475877812238029720884376676495793082058918771514809005186545607745891724414474213159694586334870172731562179485835811919466530633850979993071107548399536821477035883997476586201492602795447456456131845010959814359029425863273616945697469343109084022959343362026427655066908023601022985368985578170493241884708162123002631164741033279092032871072547662030461966438033618372233886814485653701728278691560419396524304522982707298002878840101168021415659058418373984674021444890929974056399536235347018176915627335506036128012076441052435396635875145937459279341012625935984260970775696817123894929725325394063128271617805997025132567738037821487220005428517431931765190235960768066431364231275241700779421777285378171686078827624449552992543063513028444155617443503748600453002448929990101987683718209223444602748113145407319153315551253558271519291473620281177249872440628086593163889878999659988636286534490829886804896621146721372568851525437952681321755880652549693902584069655886052972704483880953615905752768562127567944731693793455876190362229443347436925091101964270428613590712491831870546872435519876691225094451181811746814588072408496718120148661528763649931201778060667119641790004643741890109887249646870680132212803683207954604650845388452502947499286458066261460449460065836117393276898996341461020404319454985091808642468247097455574148899648759478800367342782624934747975846789875093096352212312273864212986748315811283108095934980406016075687954733860425496807650957194074298907183861377873087006756722457659307427218150455677670794985274828724599303367239149155053917016483376927130787631263389405262354489786203705717595019290774014658567659163294135923070847387495446294717215488425369255648166834361217567374292228862276621804521838107239470486062468280797274114527580114912089417313038643369052312307108111334817161009676818488388486334102625377436284259063700787181962233530254979921918914607618064472007283277682709791554449988848678559028134935619709002877629240417910700518819081598134021480514520)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [307103759260823717947415041,2456268906358843221427883907599,252571494337902819915676777259990653469,307092838319823579690932766,1339479017018075160949172465299980065315364,257527470606111626542815785,31436548886215157979693,1862084288445315304944275397169,6277865079894861334756155564873209312666635773239363476027,8544730459006614336523012912413070012190146583811189897063509961425060449125814081569858007538240,3763492480381156550302202993220,297422760919513692418054731,37783526016212301486669,1393962079372411634096494499204389175925326,301053965632928879660014162,3763488853013203656303675611739,37635303532075701672542,6277865078067270484575754406880650228051367876118804535909,309522645521220304209156710,1254941487827971066574422400548172528089720207988627448466956049005534397770224056955752880745,93547211823567677824102279936013798848865612175979,35126762546024131369580,305885979562621032960137837,309522645665370691153435246,27747164064665387047535,309522645737428272843037296,33208012896797813873265,287751354254497071139166834,93547211888903224178513257978653880812345877174900,308303093242002159461669493,425564321925098646422985334,2535607094258377719380438391415,8564482621985721633212866207025223858419145337,11329824029922811776917701660022071905941822074,3031252380862857524229050379591741605203187751888961242632037665729826164052269692,7302192384999163925776390898784893,11107077920777962721253459370807092755824482942,257528946796050270118877823,165508440006055502898292060618570373760,153688422824785160979853429190062461690782843454830350014192663229904319166934452271258243,11419337386787721629727535509585950316632578692,6179764410997132024620730443415649752323143760383610493608,153191099588375374337698046941915591795854552235316028127813407974141615625427348743199402,297428516934256595875502763,6277847120231990993955644732114311990982586498984240323250,221259253493999756571613875,15542774161088553840314512694773017967620459207691699951700353502965113869142092618424,5909877558643930505357033729280969224322221303834307566268,766340952269140852843464455857095671563030425046457025,299849024472097779044850370,307095494650952598994852547,11419370059209180655757907013413346858034371268,307103759981399656179079878,290170533644843099149212360,304684728327155587585940169,309522350427358332196887243,1393964077758170153101391494060874738899660,276871759891869938404858573,421299188261014653873204914628184561928045322455020982525235141329,1383059085762816113497197469761749139233491,11062215087540444299222900556078867617450662621,307095494650965794745719520,766338759659872937300362435719811874258085505161599714,308310325320560923475483363,232140323812314550784957156,83084944790784985833787347239512611575,9991888214348535529129167348020346025672088314,295005647204103772118817563,259947093583189105867463454,2456305175609279303395256867619,299841940598164860685458225,222469359995307095705197422,2297839181240535336194228263861,3451263196546490385145826809139546375760611444795914929816201254575053,309521760131525973862292431,2416686261896018120986900143056,2416686261748444148607893674961,2297893584083135722607916260307,3249055376251393271508672490926053205652738149951197130416258196872151,5983437346066994824218037807622138806441730722195815832568,15254194490944023158251888755448825,27830942013011812691885900541395161702642877948563644910736581039054756863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 391558390842938811527785045130964555341055428655225200662228306607744759020798463812096221994132827852373244158532226274484633499566996156029776677697003573810829588430365995829456609103699984972983261701345010122922311264714016479576562124956153916734223993133128050050995746672115978845700091913283388977646317838393751131685800144609737903220565167751561646576954039561174769171516471115507074785545360976462512470514075889692384030081358450353442099378422244639414702561887017381511644832948593026333391148515532266052424147610529083470833054030700734092182894182461762196532233103736466600843735767265251620804320811968065342131553224676895071279533908369907158447029244296482705891730578123741011745038243643982718011130619094505533642612711668013933309443790448119182085580146724169471361584546150330532290823754069603913326655361264198644124381099448266976840989912073764624412502549200072146648356168351590260059018323514353424079001582625334096302992442406301280038916370425672749992064419015867710648885894411552015389814405513745723138228462003367716922276524507781494655206173636346057056515775144745341118344410347757077995447573282511195063789702494220607956380164845672937828277129543880402942747625437160429804874201745911960588895643807413987363634030300943416587498306035471990684535217574820236369325720615211368560592243015156035937217282954150512140980678067181184658574584613696868329611726148364058659735805949302556191606993551153259265628222371130627527218559204711868981158272566490713707383667310246950823657838490286709463691523088125543087661516928419750414866714439800079256238507557235509327511192498076918288858468757976749757572181884773429465725678999326739789210690712793257985265134055177803984342145677418041955716526220777667296094489973519222820664718101426121531999411575044747074954720057547139523538130939328845443502948392681929314473645386418220285783678627760730341714152835562282762507088819841238335254728810148072431014859913824935706315990107976255747830478922463382674949150221690276224643723611242107065059016413124149089418891495559916723519235934537225565289367389664299043345228332070956616223293153642836767753813948224297796709012770868619426388005841974457982124790395826137463485331499192290436399496944393576561671611368934583229241292305966888600350295407942988367464434990165630730788674563705750572698636949439404823643744228065083764254520558451558276468359728889102820002732347540729540031120033883432115743858740657299990900511951450453326078110057383117330320856660631106917700649706631993113469440152953495672658382587260103043259644912557691339108079882594435562166127028100152235145147724729989987472746813060163408645830489384592563514727970351956085229572265634933682052392737753059325942359412355224842015853827471952509799292719767695811755226020652721229841546844916205591152262545710039324635458566626204355301065301102543318983816395379924180142704814044641103972811110556395006765753012225637930829310220024277782561845195233428861151229983353072159994697874863896197936302918070234716042793933671406472012833510885690370151884546866862892771778739716075276892565989837749692495931022528808457966170004197288877287785478593668826307830950272255690655600165301155076778494814)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [81756933848534357692519516704634182674,232135009168210984311364627,299849024472060377393962026,10142205174655927168805367458864232,307095495623939045312994512,2416739461273719729719708130536,309522350517465499452087561,37634672962157171809589,2387028896198043255503705382204,51426725805370403228738087829863182925149620394910853314813250,2525678185025909017308501941575,307093872112330767941442889,309522350535479910310223178,92816639459869129854045703139607730522177360731468,304684726615631593969065293,309522350373271147880815951,297423793973223811311672657,280497946928776286155480402,276877220794718876200475987,31731822944967077961046,309522645467177119419145559,1017791214227927064858658581561290757905919002899258718,425574948528828354851741023,85080734143412216007620714575462931808,35130401201400319294202562795314529,299844891680778949317238114,1245216940162605270151187159420149735922743102187183463,10973278920028327826402576008947264136742280564,211586961295182409473629557,301050276248127125394169206,3060294170850177880286505999735,1043057917359205851626344349659798585693118338795662438270126652978594445682615905718016089483,33832327020622881016240913838120332,167502525477800362327216089487285263758,2535609508272157360015060999569,2337507670653596796545680416148,30830500683884164928902669937581461,85080734143383199721572292067951680918,766338759793900635053474305996855838872488315874811288,2228535090779595582482363751834,766317930674529283056230779871906309249583889495858639,766340218975988224127357935847013573355991682460655063,2773102963397070214430432927194,28272141500726418332883486988645253743383036734085499266943047031301840375,4708299265762925123422886476097711246693537771615523413502,93547479214698107611713732285858088156216189754879]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 176499681708287270185696632722806075672320196715675253801179352661099033868148129552121153826151545869691619000576125308063863191291981798632756028559231679927853239735446497671662054031971051212584143423401301301155270255366555831949286357356898518318942192546645411575834271384817682446978935093598032740539089155793640306523667826992962782754014423546986956058193198300061080389875767276042399362324652207415876199284880388391930019165878478382882944263589711516714597093423012615139500840656444172944245908578945728419144392314509482907160873394991965437188848333436106875294934127466982917851138896863442668393617984951178292567551751992461156166857851350952119501191250196768243237789742112546080170132579494500591422744610217475593566919902589085134095764877809696350803113834285590190850135560103279796174694890181001764927474716879303908774714495227424396320479363440326440401762748954877340335025921358541213072667859266165304783705128779794728000261784502105765664244586129249793872327038512575111170117896238077043531235962713313086488089765104324744750801010034477295825257626223582588318271289491696041686878358451094072281764427941230281960997684249033924304460413260088375042215247623482425831511958769869836945597216044785412685016433715911840461676348870581922282627372416624062471735618472093913489954624535461981965178357083148366004837565366536724869064774193953017110076602792656310258444265221885781214292274341452739719695498781890959060820242326658393023524151306176306957852822994626018381719470691505796745651629729963796891540022577375024826732407455707972761538934073631654093229170672634574246589806669411812079167193199159817836970559346907821181034500563154412198228739480200358537357908916844711149683783716863343699835421806379057870061407560084143948883450350424133142275820549145278718876409096187850670780626889382314278477782202739952692297677658177091364984406988050377491132177248725238895901781467221055606044009936329293106801861878253867900427158881524850911622225919959570405206748488459592359954315591166421539471207337943445427249247222852985683015232107195189051084463328819194065586198311853203586361676027244355470667785822535030213080822653736031611805873447358647327158481184313536798276111342616389837481578424273429653648378939789784839825907866159544385906121905488239778739025677927199740763285041797807491524403593635986777332692330755175914516149250759236040964225444740119434553954960213199993619946231646477857881358984937333354980591099502430430876861372507319094288715868473164987975485767405886172544896393614976891641554381484592565034758308430083955142767134197958950729522389825236980820128292208398515248260223076480350049697141214978641411668145171671474382681703891811347706525799749941955409881506316614803186215602575909736184138209647525115130509206924321908450134596614536864968396940533438414494334651070006148492034512078311025383799236930161669401022245431533015692815938274123179671106705148105293782901949185727652648403636719271593880648289059477642203950068585305784678960561888651672273674272196672770799424568003410739754162801763597554994815679770156568)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [34535655960183508999840,167502525477800362327216208232658149025,5513730381170103432352654407700107072041613949146145487791344612155045,5351970701167199593584652317177989287999791082610902052904722950659750,282916093842033504995942057,1897311298961005107460267662936159419875424555489348863674574618927485858127453866,160191284663678515975019053803954937515,167502525477800362327216087286110658222,231605383173950818781770954948261648015705477811154397906007034291991115734778,5351970701167199593584652317177989288000177351337149187230874595663611,5244130914498597034405984256829910765305628773646986897306460154666748,5405890594501500873173986347352028549347451640182230332193081816162046,5338490727833624273687318809634479472663398398043429607427994966990592,5338490727833624273687318809634479472663428121904622507651768937520897,231605383173950818781770954948261648021142018366575586400694333042150888054530,2290135962140339031515321570486761058729631356221889704659218921391881476117405444,2282725268429150795008213027446204301653125170399487437704152370782967822900043526,15542774161088553840314512694773056889967893642122482606774042081837851362760111988488,11285483912277570060225817953809293029377154826,2525685431496448285460685856524,1897311298961005107460267662936164170737229137421033494267088721444519285253873424,20608829854468806752250213144731409,1393937488654420219593461337264617433177879,93547211823564356620183649792436873920360772116252,766338392098941560498872747547492671403431167304507171,3050356800613450082207563685669,11329824029922811776921328437480915793465941810,25962752021863400093065534578925363,92816103975167097295223360086287843352082688876345,51428246235523234512908050448310062563086475334735941871705929,2535592586705766480248910159692,11419337386785044262518497482810031001059565405,2535609513290716679936242851678,297431321127621364546641760,309521760167592153471819618,1312282351261240767002618804270275799916394,33797732176031713468267,280504588657459513487662957,93547211872543083166538228444826992582426636427118,51428246235524696148170162184299462051865101295488678280142703,9980015230933755707253020429000560,1897311298961005107460267662936164171138658891860654615084721933764036301123526515,93547211888903886114916153177485197405806718197620,51428270749464481311425073274811337513477727947635992041463677,308311653486127635640917888,2934978495667606439996565078743580652906713809013439741716604683180450384887324548,291380788206617160766234501,2387036148129485328607315795848,93547479525074174748052057464857720778585917988745,70160375465556296720184666398572516178214664970132,11419370061872261125851472905888089526127927189,25317301313115492960526698240956916916354601285184783316324439959554210265841940602791,1393966071680808185516437189654403637682088,308312833212951669333335977,284131365341600692288200618,309521760131561157966471084,309522645683327904588472237,309521760131561158234906542,170161387176930189171688992230809018289,36602375933722696130484,34535655960184314306485,84045889954503084029940183836620919177410264866744,304684728399037254392520633,70160375465564272656255028606989563297692495814586,11017657159269254355647312840640339053538353084,766340587072137484364435881635583148092899376647479229,423142632894703492829913022,766340584351424788748010995026748920099118503960387521,15542774161088553840314512694773017967619477958568745891222115278253982168576593895364,11419353687769892757917281840302230838707691462,28272882905842184914711892765194917067283368205894158183735281217898192869,2446390776733038608108956262375,20771713024061091267226200766685163,766338026723559459667904138578291666603915471012863980,6973078021123980448958854124418418717825289030390804876921398203329087642112971141147820375638804763363418111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 56721627216190156150873964314066812988298885136200677172865722583566971840861133417323305430299574247255593961528806800990593096981531688876840551794908705454686015984413292844876072504678559868406851448842199704046260728657648945251858654758441369074826863893013238867641747750509687102153546477273950166827474771467711344673938917381897851429849037268609208974068665828751587714092827086467328324207297353873682352896598456253348924690554288365455638410011452754929244432896159787681883190056880408168692056501732966454018420657506995584965747585509656047771619794806683559301527820079496042475926643497242079679359219018403084607845631031995597457526447090908746075723343043475051757354642247456407702442923925299705381885999381073835121187505476105753674216974901754276529196724138007677828119482091824903764469931412397733399741016731313258944543372843425181067590181521430171566824184166778815868037646122586025931130777271845020166802477881517261975663090263698486266328015167015419628115860003864631159084036369247199388229677603845694807169933995378334965508287168598894849246946946047837832444503572965391859533643720671607483442296912418356708461072378889881037871220074572535921775343047407201789438009458041986612488707681630110901013670716284857259770403173946837684688927656312427895713341092748978788877257455465173590909370045470702856979700711535063870771523910464959720979180900920567015412247224270523234386534216388853058150586493943132835789986264794897601868846916320770733574999236326740909063492890364450674983462210198591595978368352026035477881807769233592370884025131039674379358532987064292553996294179475563409663757908141001255515937907294363779957042822084992897141567650800520450913624542534460476021629611578886317269210661805655009663493503278278052683624961308012535642115287913473104449800804751363372834789012815436709646709918218039391203813450780187665766725116579345742878328973750158744724005738592874593613655296882072747511148072311491188535982407483937014915727808580486861529345858370077712281327821630077026356969847331908394508787901039846780918902044113269416220176759686345974059852716371103449003865515932269563942853454818234874742137396500209757859626432872394341939750814810816604853129220130184194910674494014283094329680153713479573366457114858129342236734306067276786565764655258062179067229467013235044272462602941615260275739135539389299310952751091639932770115679319466541542968736747515223905707803526116947857400603351273695384777002979416278947274344917692269356014068956769697146448490413528815089684989175790807840094871813654628998104301214063183566227128913634823894749086987217466045829979038458321089940961524319747164358583857291761476856095458158795915172699579237236114362589753832123022701957870052365172661738497127221657694686099295828569348272468237936299116923704914523069409117839054115956941093128389780094239489212782994063131402281928931434622298313329254459661538955530686778690977537178712237843474480130206503261484075153041644303283314910561922410180406331123785356256700478567803569999300333488047584901053450860564823975454850744999469283301574986916550510147610459657293181931205053179863119879378841073051072463539409436508565019721835105814438344599418203794647414896444)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [757356370418572805170866969068192832062849954147115056,421298785594734325830840864115157708650577694039425300803060408379,15542774161088553840314513097267694724278460137369383989183069330700335684879840485452,309521760077504773130821709,421300193014131101761611872810578951322411511023828885958466904142,421300193014131101761611872810578951322411511023828885958466904143,272037974930653506043420752,85507570019573646676069062616739358259591410786386,757353812076942068285213546756008881451651485842972764,170161873984532893266432414244949893244,396613205133398434015926821966034810511804190096077080740622672007,421287737797594343249822415502241304032132992256697385052871074011,6106150742760096272520891785794861475525836686253899555037,309522645683385090199986399,421300394028652872132421933382446418597215729187591911560892031200,51426725805370403228738086500229538948160714082624844786835683,6204242429266353832287401025557121144837891034344911708389,745379728983998357951338722046785270912995499244429545,745379729519216242716073677443642509456556175387959530,276875449727126210991497453,6277865081721515412104016666663999407751250983115472871662,2525689059306906763283541827830,2773112635984218767575747272952,745379728983884019088125771784442925211965021771702521,421299188653489171395685334090156383938267932427681832235523547386,2535592586705766480247299547389,88065866961703861408969911299680970183917385982206,721437044321079280973685036669953251926392315942707459,297423793991242603572076811,42990497244414018164454899234019206155108828426101293579673869,1548300533113797800938356421238069318039966661573504808262575218547436845320078963795433169172,3050424504739119251528302043414,8564498958198601492667529704609620209337540911,421297379523945599214349764896995166980062135552589062054750888335,19489294636438305747768312520486366183103864179844711160578906104262898657056518873492,127326405927637433059856491292816955181289145043867548166357089568300380586032153563537882,231612340997075536073255772995913417506829649138592019286244445096381984973308,15543241093599655460002391318367173928309889414522057989765797409548245166549594710527]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 94225936163971200733952358382179757302048947566083822721390159556324519775527243485615788832241976894053470718209892500639694248400832224885765814056361583846834100590128256589756601024204839400598911895874997347728694089701864114064181226345509656983869910786122000466436638207889664349804385881276031084924209276305105368869144610843129737929525183015478768226744714187087378979901765748426001183043235613931809979406796515315176633239288340517044755061925583412926467495121972750732750375799579458731422498859550086496314486575802852212592495469950625555819946234414513658571342323199295411407277455383755677918961006743791145827024976394280598101249101482329754502795486180262909601729322854169537394734100419315675918690647036827179496867459119988550490082950365174285289962784465116390415165669635965010288781176426925608489592616256291884219948633725466164174253511973193678985675754982239357698113213068307994330046380669213243600389158647435319420513997982655050750802664888790014916429494084804600805953774142355982534853305000254753537248581618046111298635776065263984576293417385402827955474575957626176259933963486396641158261072971000129532919603961115378076769268620951504551388393324188948340225415413044805265874664939852906566720773542221783271361988516009019106810286780148452383435198832079614741177149566861640589086000372054305007960028324154205370662702310642679239503641576197931918848637073103166648585382329740846441088747118844585751561835753707944379788387734969514061762147571775149343589166884695439059405522977669634184574695501017136309544796624530563167013215852233687858170693352144074827137760841392929907524125813127132094715829116813119626624339982935883823873316789412179881672241688089928714751823063884238727645876229719881641843110938845423136149895401757473985003879633454520277998497145504484276731831094526507578495816377282631433478053128988973006236221434404688620185231650065333494931699283623078242415410304083810304847688641743353985267722903775167520212310790388336573792189543595417177809657724758599020403255515659408619366924160561195799936124333391747209747695168432620688087959642184047471182555854606062402553343004119796075545929059651924112036067013495453719668417237420451967372702255455111404816273986815769486212203924047647280801422565027234573009241735569736896022939662670572635110557314345842245178583810080461498898896141354841151800620803691274923317191808660672132241175355768726985870668034884068572127699394762138777663621267526941059557877032399810479460857165740122408275661855259911549758240951948110469702318500919141798694661349050857392189672235195524334251858907820314454043484602608614038562351191073324909419769252695722182253921173824406659730850527265242293092917141275759781073133058619330190004771283619389206669766919191458103509150929255279550844175853379821777513982723890945187998685428891666561072847972658290106036497008983149272761674408551738668863414827173685439033232749515549904679409321335799238327595504719185725151463917288440404)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6277820162831926334118094517245816692412140904794690069015,766340587072137484364436000492338604369539564440494624,421299187329245390578409782279434158597657376821747611153867383329,51427731245166773210786448236435845872190912379148353525948962,421300193063326613743844004049510619430478565472093598870618415653,1897311298961005107460267712068810391147272960001647294321259174929371800434942519,3451261558474634534814720789020093679142392895459558211999414137299512,1897311298961005107460267712068810391147272965986986586239940956404034502996566589,28272977357804578743611377635385398879806137470208260241179772621291463268,3090490882948668574283044218866811877811433484248054139810535374448240366875091649,28272977265655520015552867890010042705279281063482536821011941882013360857,766338759660052607719486946290260751638874565643772662,309522645737428285728432889,2060180081139954184440602862331,421297581470203715114049438220190457605330424141513680552621155069,421299992220591018794172622985072622607541232629005822089380668159,421300193014131101761611872810578788756108619875038859104573399811,1393962079372391827055865933119990789939976,231612009672731985103198527574223191662939027349955951369541330358262386041631,3316451952111537408605863534588565633373687848888090136532463914492712,49419254849272266110913545824782206922066231369984272076546867,28272950305708852864913075415782798367424827655946190938403019071574942594,51428270719531465964822608531906387879967051431122951887823747,3451292826476261220923722319622036517331652403505514682933555766928260,1897311298961005107460267662936164171138658891860654615084721933764036301123527557,40178159501543782051129451829504532746702365085462823727178633,1531978380609461174306931014171848359751777842422968052920717081490278504052276093646271685515,1897311298961005107460267662942150847399030576488083304823082110880091063280509836,421297581200436604320165357419873957057469877914124446409065669569,3451189148037892859902545183192853085524912347174474001868828403770365,421291152957795141479434636457000167659645479255436269673061458942,3451264850086228344180657181178030563493929889835621356197358471652351]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 70231458960180065448053022256195077867608520649058866127415373951117381067824107108240824640926713496088409734372773488350009346559140932296981069732330977399781101598117991225032841919305678229830379767984968939182695531659563826431234125461383575064540817111242352905168252036556441284439339169065116336912615957763401758063331385025178546738380546916362557005072416208891131169392293230911757329489431129883332750601542587086181159348056248838366249858914256990685484013877670422799121774088692937649339367617879397973589596150901906778294369645055170015810751149040548224239982812784071565514719791740827058039833169682561941284141311108838798899839348967879350262783271306415624767644963288282902814996313806060557256575002650551390258245344003479125119635101262418752537408486393593609201224033592454585862636846422605313218545335859380603373100506976154202140861185115387120301159540623951191714821456631772713635752074594699980833579507749548842025570918448241588209535335582165671219219959449311443470479628301146904555009844669412979888457299163587218858987924042517390406966295253056581310768858479121055948597850469288360367305056203968206047529933351435826444192333608828386463586690153221828766646667080649830502430652165808376710973860546044324786307612399212357676451322265418173727159380782029683539446894891742721708297296979750044821605162426513565516641490325252305948363403471960508094577484731887688156271148825687640023653136272524832089214357707406719417930668979489564723932614336952996417881335369683790468212428221539825085378877265908534526032802285581137536597171266484966624385655099908449904984187576764563903296018577328145168515259718523428290553684302938818785879286376889579223975535174886892501511116803814901396963850948823234902224643842096298085199893635695895361905238162767961609926069023532416065931903512575773912826293779417411128104613941168098067215521721768573568650053202274961223345360653815294002190921853372589120187130960579275847060641601595079563195713185681185988236368256139295626709873617871831869304128209213106727387678661999874311752458798171168924187004399769260617020053018110223620622792055478888036070459660272270469725816043053798577644205063336577822356411167064149957149374385936007738223764357401399630824195188946152641066587889113908586970555678683524603205874362416778199268702422267984183348725611827924776687134102071466801264500481280684771641823113104474659578118622867853671053271820299927452130171038567789268482613180332113176057127751105109564902311356987687270784178094933103266277913559061287963329957385901811404954722587347539863437198683325240578022943832707656266295534261391725138247893745298629399417914362248700021169408772840471515734489575078802841848647483764927228480141288613313333368104155611166262773715275986240014550772626370410394789863213557416767437424467631509775795982703993947379719199556743537503999035088070901236205959905480881724257008782689009565932)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428123575997856291348944679199382500953709273385031920165891,421300393685227204904562541689960569776236144481532880238962713604,51426725805370403228781654607626892014837131182103342611866630,51427731161358423319683151294963742824908378899998557781533703,51428123552052613465319431267350210201730128279342233136047114,421294366931963374075402607316119059722470311413023139078482600971,421287737797594343250179314545679499573729596807820711561904169996,51428123608922565177139525620491994412386133140193880248329230,28272963856442899897290021757288486575033035301106571635481514391610237967,421300394028506206058521645962230303857905401612130443608089601041,3451282942601227285463047834423893130530575894374534978430312562205716,51428221703602957360294906437107464719188622860774449238942741,28272977366042547534844222046794367365986146335875945564018073182521435162,3451292826476506420210991701877362957457062786337544038060416021472285,421299991901754106350060665301126454311184982016185419794878997534,28272262827068840523601307485566872601767144823848133976607613265479377952,3451264850086645182967772702947499380613655023508958913058023052583969,51427731200269442911981110589218647811146698015318105805726755,28272586382632357146543310543547368055900374216971298601885823070400586794,421300392532778584821116406077250049842907709082718586716711986282,231612120114222625308340608234492320562565524186898950949414828059270502065265,3451292822056372429592569574850304311102857598791885888224082745795869,28272734688669911852549976971994616006475999101588868079302648033717953822,3451292822056372429592569574915645171854223011247219493915149550921024,3451292822056372429592569574850304311102857598791738260226094759191899,3451292822056372429592569574882978064629812918754735531601699802621324,275660766541468859902043534,231612340943129316273073484070917789802066203375054331979192579092199513695739,11419337389446745845699472626592179471529027071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1509845186534593993165571128897402809209991875466628945004264394603233756537653679745966574813262688474772302719460381227339619538207769181470878259659780024306703133390328295627090448012513682098005812942490367500335293683341710687447153996471338076136298788939537911157394406657368994299656711129904006531330563777667968386851155457021739087398340556039919035939337734784305292430761313733920868952773148217241558010016479641440869055137920873244278447090763130286810073812266262134248501067335070652787157866243133464119819892149147867414275306474619396846701178646031686047329295162963593439688555098466016229862742220880287748312220904866879491137880631835845600356762640005196482455149317078826146544970103054567697061974663181132775979121451442673153756475614061360167239147747289597428225068707700320621284316629157375954921749649112816427772610453341849135903368444705626988366768314461595486051747530031665378026842031524132739358655906018738330591684405652353624639978982482453966608725234516322440034234180789362044531221684295459643669601495105855440382032704448986677816312925905982280957151463823731134635672931503551348759181707265511398675795930864784798515923577628919822155160664635074606891973310378528196513454994458778291592348208194100152374246192834888724874683611505169209972614758809178057273637367226751879050073410475208951180351987384588283844054790476718389203883501010914659953605229174524213868778660351573476811030133017583093909776542947108557245399457263639495375449095178169757161865288085169304186085147461944129471414910962143457114980512053294051509022484136277297487376873061608794466411142800574573009265380735335988129435087498922690404243848235812267425390012499383655470571635595139039072495511155668602893600273468596462801206659475050732757198863172707398182764397894826736744441916222485218395794034908875079019869939430115915075917765035268015305298131323996219051312114180924823105951975221028065311374693468533299282613290877133791967817089983205000587957428956593030845157606103646526702762545247375420143408908624242269124090645239337852989624918068060951382127255589354754381490982896723004054047137491529263247727827363460921943022603979759233321085950744102387503784234043458666762092777962540861673833907235076641165735787864866487435897073808603151082860626315022781240031529108013133210370477705674828249343423112407731437433656482679539299020860116871321851278351068065687327551857740765960972956931748807631635806948534208217811297416862603753262397951598220069302665172123762298461955762364397092882939058568187459275302988965489566469688074973225233068668076986241499806218179588771781789382323510725064635857467530554714923922247416692114081389479909013638965495211428195820791815361185319156024777890809621370117369745772006147378650358370804812515068414529533180475360461327662575273446229714287360319435817161578502217340252915469575093908145882952157641666882664635205641609007732956884534568698830113832667074074259915932026736857877698332146683184290247136675934)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277676489913379300383067199477542680768888244009247713142]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 375 s11 9728 (Replay.Compact.unpack 375 9728 375658127436989540311198287796901501044642154417863665396155163717341994066381505399577546253036339850523869446773862989746559117903346610511511157168377301052374585448356890386179200727041949744230865514859938011528637027804813250321421473454757469925784662887997109157342167400344803527283089567504593277296899295039757615000416842483752131333106885981789326064660633370852475767344507885792043362331381192868585575708457759692128438103015358038374149378004543704993986656551019212832893486306035703963669882615747590936391581695036657965123200704401887270914063062581237683823708807328577363221116671570654060849401844025526929673487638249505328313869253779434424725359493283816610855009107086751855311082295800829811716590247365029605662715591166374137573945865890228540862507470499207885636892866631336376107046276081813530915271405179218597631692263900571282895583388766393566548166369943122274214777576137460513176189607241227576442006018403171946065174064628640613664660343839116064445071855458550496096036352677671289095017696587192697279843370304601279630424854533201484799569768824119361054417039021370605500069431162653268097571663522781792747384807332603927129260802390134688438680124692790382726536158474708076069019683183916250486530930415993851467237724173735113646674528894833194241317282179879158508469110049214891312658734885007922280804553689247225022769927160786060728682281480682131287262616857114290222165737818752402293369099161818045640025523648817219564354039475301078154790784938535197838520176123688133070144559236465349387324959080914567282121788896905574736119010848183789574218535942009463236300762442566103040466026794204581392509351657437576374068076395227017039237096334871619492265238227930381666729939641041019170374991849990268940315855282067540828443493732423833949883262475857295814906674608979570974499575155905267695014641671955128579638443077567136720980870995136888145489287429647164793121472909524210461348315638190128154103009220372356518239988607702207021909248979055787069547082371485158447172810844032170816033871432934306878427404558717941218477479985193154158233634924450752781169455864172436037053228948101238144518439995406929226940766426370268024436754430091628556)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350746029950126180821044682842719973317752298679759273984 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10102
  rw [show get s12 10102 = 115792089237316195430350746029950126180821044682842719973317752298679759273984 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have bit9 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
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
  have bit12 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430350746029950126180821044682842719973317752298679759273984 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=60 ∨ i=63 ∨ i=112 ∨ i=126 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350746029950126180821044682842719973317752298679759273984 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350746029950126180821044682842719973317752298679759273984 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350746029950126180821044682842719973317752298679759273984 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=60 ∨ i.val=63 ∨ i.val=112 ∨ i.val=126 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
