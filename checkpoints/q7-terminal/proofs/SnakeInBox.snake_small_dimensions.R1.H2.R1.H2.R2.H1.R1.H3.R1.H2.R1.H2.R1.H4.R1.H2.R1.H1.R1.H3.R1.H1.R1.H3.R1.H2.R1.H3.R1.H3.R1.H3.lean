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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112710479126669) (leaf 7527046280383705464964)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))) (.fork (.fork (.fork (leaf 1187857) (leaf 18143082831885)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059465) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))))) (.fork (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)))) (.fork (.fork (.fork (leaf 98416291111043) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 46730922074131) (leaf 29139004465171)) (.fork (leaf 46732801122323) (.fork (leaf 29139004497941) (leaf 29138736029701)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 7822230218758660702340) (.fork (leaf 1237015) (leaf 17044108140563))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118208171532435)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 31338296188951) (leaf 48932092846103)) (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 6789122479188201341064)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (leaf 87421711769747))) (.fork (.fork (leaf 120407194837147) (leaf 120407060603027)) (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 18143888236557)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 121506572230797) (leaf 121506572181645)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)))) (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86440483642843358226989070)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 105014166282395))) (.fork (.fork (leaf 122608365609119) (leaf 122606218076303)) (.fork (leaf 122606218043535) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193)))))) (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 94019452690563) (.fork (leaf 98417767637123) (leaf 8338730055520019054755))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528894275619) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 99517145063587) (leaf 125905424130211)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 8412526040113556504708) (leaf 1368103)))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 100616656707747) (leaf 127004935774371))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005338427555)))))) (.fork (.fork (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 97318121824421) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 128104984289447) (.fork (leaf 128105521160359) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 97318121808009) (leaf 128104447385737)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 129204361715875) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 59926672416811) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964965) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 1433647) (leaf 26941189349415))) (.fork (.fork (leaf 61026184060971) (leaf 61026184060967)) (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 105015240155307) (leaf 131403519221931))) (.fork (.fork (leaf 131404458745999) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416622097)) (.fork (leaf 35737416605713) (leaf 97318524526761)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 132503030800529) (leaf 1466419)) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723)))))) (.fork (.fork (.fork (.fork (leaf 63225878470707) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 100617327796375) (leaf 7010591510958326464662)))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 94298575369917379513745432)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 136901614297241)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 67623924883483) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 9371810785588751483038))) (.fork (.fork (leaf 35737953509409) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 4899528711) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 114912455614601)))))) (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 44535388921869) (leaf 51132458688581))) (.fork (.fork (leaf 59929625469003) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 130306155323595)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))))) (.fork (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 101553901350691461298487368)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8855378520966094717072))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 1744981) (leaf 51132995624981)) (.fork (leaf 51133264076869) (leaf 51133264076821)))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))) (.fork (.fork (.fork (.fork (leaf 52232775721031) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (leaf 9150562459341049888920))) (.fork (.fork (leaf 9150593986187843141784) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 122610379350219))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 53332555767885)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))) (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 123710025162911) (.fork (leaf 9371950412022486253726) (leaf 1843297)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018385) (leaf 53332690018337))) (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 1859683) (leaf 133606166798563)))))) (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 57731273482311)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (leaf 128108608643271))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (leaf 9076870068535266394278)))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66527500738633) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 61030211084363))) (.fork (.fork (leaf 59930565173323) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 130307900137643)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 139104127590605)) (.fork (leaf 9298240007368016167084) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (leaf 132507192090855) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 9372026984762366017742)) (.fork (leaf 9372022478413690945710) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))) (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309313715) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269)))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))))) (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421687)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315)))))) (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204713140467))))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 139104664527069)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 70927023841401) (leaf 70927023841377)))))) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 3162371))))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3211529) (leaf 3326217)))) (.fork (.fork (.fork (leaf 3162383) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3457297))) (.fork (.fork (leaf 3358995) (leaf 3195157)) (.fork (leaf 3277077) (.fork (leaf 3277079) (leaf 3408153)))))) (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3195163) (leaf 3244315))) (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3391773) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3178809))) (.fork (.fork (leaf 3326265) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723)))))) (.fork (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3457357)) (.fork (leaf 3211601) (leaf 3277139)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3178841))) (.fork (.fork (leaf 3227993) (leaf 3178845)) (.fork (leaf 3277149) (.fork (leaf 3211615) (leaf 3244383)))))) (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3178857))) (.fork (.fork (leaf 3309929) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342703) (leaf 3482023)) (.fork (leaf 3359091) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))) (.fork (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3506559) (.fork (leaf 3539327) (leaf 67))))) (.fork (.fork (.fork (leaf 195) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 12885426183)) (.fork (leaf 12886007872) (leaf 647175)))) (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012)))))) (.fork (.fork (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12885426187)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 1695755)) (.fork (leaf 1138767) (leaf 1695883))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203)))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 83572547584016) (leaf 86871082516496)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 105563719991326)))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 48, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [57, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 1 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 27 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 5 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,81366276542477,46182978195470,81367350284303,151736094461968,81369497767953,327691245096978,362875617185811,433244361363476,362876690927637,362878838411286,433247582588951,433251877556248,50583172648987,59379265671196,393665164447773,85771840229406,94567933251615,367281180872736,376077273894945,393669459939362,376077810765859,393671070552100,19596021797,27651706918,23354118183,27649085480,55572729898,57720213547,62015180844,53959954477,57720410158,62015377455,62015639600,57718050865,62013018162,178140481753140,230919187501109,230921334984758,230917037920311,459649822396472,477242008440889,512426380529722,442056560644155,477244156055612,459649820430397,512430675628094,477242006474815,512426378563648,28725579841,398961164933269543421546563,55572860996,58794086469,63089053766,55033827399,63089119304,63089512521,63086891082,34536232497912903700556,178141555494989,204530908565582,178141553659983,204529834561616,239718501879889,459650896138322,521224621297747,486039175204948,521223547293781,521227842523222,486039173369943,21745864793,25503961179,29798928477,21206896735,56109797473,59867893859,64162861157,55570829415,408630210234900743977504872,208931102888041,477245766996074,490440443531371,477245765029996,490439904563309,208932176760942,204533591281775,208931637792880,490441517404273,486042931925106,490440978436211,230925093933172,244119770468469,230925091967094,244119231500407,512434434576504,525629111111801,543221297156218,512434432610427,244120844341372,239722260697213,239722258862206,244120305373311,525630184984704,521231599505537,525629646016642,516831405510787,31947657348,33021399173,31410196614,31408623751,33021464712,31947067529,31946543242,31945494667,33020809356,33020285069,33019236494,26577834127,26576785552,22281818257,3664450022650534889795930886290,66311590035,67385331860,65774129301,65773605014,65772556439,67385397400,66311000217,66310475930,66309427355,67384742044,67384217757,67383169182,60941766815,60940718240,302267762492004626020765857,274910391472290,266113224183971,266113223659684,266113222611109,274909317206182,274909316681895,274909315633320,257312835670185,257312834621610,257308539654315,556419732115628,547622564827309,547622564303022,547622563254447,556418657849520,556418657325233,556418656276658,538822176313523,538822175264948,538817880297653,279308438048950,266113761120439,266113760596152,279307900653753,279307900129466,279307899080891,560817778692284,547623101763773,547623101239486,547623100190911,560817239724224,543220758712513,543216463745218,279309511921859,274910928015556,274910927491269,274910926442694,279308974002375,279308972953800,270508584964297,270504289997002,560818852565195,556420268658892,556420268134605,218839483159155665702949072,4107749085576597714,379611858025047785011482836,3723878398533908715133967536342,35421892403824187412697,295012731564574974149791963,2416686261896018120986900336860,2505817944281789580023870296292,295005647204103767823323367,3367337155829698736959615799533,311907879299243541086212335,23909610725211147210992,2416152818,4026765556,6174249205,10469216502,36780085496,38390698234,40538181884,44833149182,3490025728,4026896642,7248122116,11543089414,37853958408,38390829322,41612054796,45907022094,129756600832271,116561923903760,116561923379473,129757137703186,129756063437075,129756062912788,402469848453397,398071264547094,398071264022807,402469311058200,402469310533913,391706724319651455163306266,391706724463766643239162139,31289353326164871090460,33650536567599693697309,394124871286943072905269534,33945864629959086248223,191337842970912,200133935993121,186939257491746,472847183614243,481643276636452,468448598135077,472846644646182,481642737668391,508035851194664,516831944216873,503637265715498,516832481087787,508035312226604,516831405248813,25962752060549764298616001279267118,110874169648,86178107697,26714110299565811962163,379619974628471217820340533,379620269776376397173166391,257527913381994995692802361,2079954478262363281442927644986,3179184782133857213496648732989,111947714878,86177911104,110337102145,111947911490,102821105987,110876397892,3050432971794649084212494340421,114094936393,25070326037989090799962322222682444,25475964284228668315065503156441423,461828554846805744978694481,461828554846755158853521747,473913975381508598435877204,2476177510334555939557612818773,494455678061052546466845015,2535607095586705494856107430232,115708039513,2297839181240535331792960917850,24339961177120204072243441976840540,23041778044314926414897535674814814,295012731600610359648588135,2060145022143449308805405741416,117296390357397353511685126152612004619517305622889,2476152119350389026202514690410,2139382855178826834701491671403,2436553755900015486631912182124,113021456749,82956423534,116243075439,301056917940763964056211825,2416744296976998214624686018931,291385511383846930658562421,36750364204313750999415,20771653705709708026163038458679672,461828554846805749273661818,295010370147117758516138364,278084965896596592349352318,19797493857452180284986300823703939,3268312835528038054057002471813,3060342529211794655077981491590,110339330439,102823137672,2416750342639168027681126224266,113023685004,102284235149,110874038670,2436495720376259463441191375247,28042366043830084112785,229723062631056051436032402,30550979072081988686231,2535602258997767020459779199385,102284431770,3773395991840173693419877044635,696981374102783336584288512231770890441116,30551231273664879989151,113021522336,110337495457,696979375635865440794415236090395668844963,478750269027835068952154532,484784271504135513069195686,102285480360,3819501137640591786,696981373615926277934134157719443315626412,37783490022612003590575,267200943162201960253231537,295004909280271238586569140,301050571450086497807700405,2525627403204806843238224007607,267199172274832460008264121,113022505402,27747218134252147839420,37783417958417406103998,309521760131528172886528447,3783299521305122794240196153792,2466236504464184582819367489988,470287788290532664729211334,105505984967,20771653705709708188292620749050314,1938474340153056681989179226570437772317132,470277161668759962972721613,67797605706495997883648211980384342481,309522645683378482124132818,301055294375075096216506837,3119739471842978618173023195608,664302963572076130396118206641637491347929,3070244840157428127491185906138,2535602259293131225968621687259,2139382857244862184151906390492,3773371812585659403319760785886,30992789678531565876365894257316319,1881890119114936044387171766752,27009186215327559356897,3723877189608053071708579172835,309521760077484981921518053,170161387157184808187556202357419348459,461828407236833154376339950,10304702164991478401066422056653297,111948763634,301056475002715806500065780,10304702166201142054406405964435960,20771653702081897369456455469699583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 30282242140664163026640023258807776909679769421723279181665532627643573181313303351818910065231834959985860922604345101500424724543543769373435741903196632743020705465676786112126358402321781836529372248960472947200147615637794689408842537886072131408860600373751623305594975467911693002078456016542370369882246283573623787216842429634230417917393422720900293372736752655315320762246568267339250359456940118549736392108737872874341404636082683466877943827410682127578255586297163734535587309721021972433696855148072699999674837582972958091834147923434026077451014179515965832056785357820674092491445448021995877410911691853190515678830853970434619203559053041334014367862183746280734713019112449160131000335316366261692848666854019914232850560768022888070179307127859558354358323171119485087968325133549395532313448072308865900807839701784283880116306916849836188015287256251213250784240658072275316954567467413444128244445104078639569521072068331170674841044613058703469772921863482966044823271987609655737555219284811091920895513272111754947442971929124534248498374152216457663998428503253132927527105382677367135312549126645387639224557956773017550908543638084806477426759028448911031302934126095987480741827368584207225443077753923854174283756405090098503074148883173519561935547955597874773130746484797649582334992144558997633607502815752813568267172081129470458477544922932078376662142007523207030841666014842019351043996578389707086891333367567573070071229534895267684971912547438237265364947748853276243435244393996604058241420209682499537771573512904872898131580350213171097958986776028679575172518069183772861119759349806254124240526565379955671769409477790168963114547374724865415045591870159940207554557873779448853171397672350409344087751891446630873144371720548619105769928969452772839400559180607871394614270577500004221296394788367915693178429619537295223943683368025995031185303502934012988067278821330856791384880100014434106678913795899956184510258746424832799685078213685610681024272574395298901949937586111420189265604194205230565490426165089393831521562878889322724370248653390741264893968647343200176935866845533832898822416555511053194648407157975068910410403166795571667924510401272122361263752861490985675686836368882046899581203391643768731840687793340081582743095176732007259908413857098994503800812957972160312357041194975239344755162070552824054015129868421572754713616401916702523433482028177313064021370349161210672739988165411625755162684604718573438873538136319904615042213669630127656287777938073222205506304781761022707214198225507295354108754649878836253826320693082398516238801395933697556506300208788229878175351918932537603177650072989099653889121140275337248047418412091294426505800602127034321922045476432266438453365061897331833881882466518925935739074172587671006074574456642467959307072346530384618028845443851706811366492439819024196941362033305776025740364327729351819645431879437557349103567462591990448227581854819751982143276657112729608217560203113825189492274522380756305631056688255798030327662508665133587285724909898534976979444222451261622177623797291036445358729399748321331571514472804839416059888822650902080264408024609171823532091436744992727398251401324387947428740235703600110248860795849098622176670782501408961971592832570615844505893052445188423744385191066376571531310817594461029354192320416134605070967783490820314649349998620477719190884629051188274578524406287620237152866775499549774957378396245533584457167245841556253163078215871715045517262738942459287364382833521664099088213695185767810217315654229008349149776753595688103726767557379492677414332344723519454968745228562020687835188317304348215705546412098694806265980766818213597844892403100392361101194796151651742871178919969469422724994452751347086375493028220982596120184857744723245312499434478791158396812241941275170875861097854995807609900732887163039784115119087356447380586023338666650615235455901146130228961801771813430424747221617415333087226127931832636437580450615880785698663201816028347669100924387323406225322950966506790712587373368228984608439871201851477154570503412632552058770082758305410169376266293256286015902096007805721899640650927921229088452305827783940014029187581152416769296551695327047575763515283426324397716704261562171394)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3050424501049752422387882791424,111950074375,3793203041324257920268678074889,102284038666,3773381483992414502928971338251,3783299521305122734857978089996,309522645737421677652578829,2139382855178826834700954407438,2535602259293131203978389131791,20771653668229170118764887961440784,114095002130,299846219936483630902153749,3723878399419406515654096589334,2357267556681259363553881133591,1881880445346907620353327534616,46773449806549502104435078530350984275945695023645,2218609808767253543252852675102,2218609808767145331504047919647,2079960525695456527984223687200,2377066133794935306396789117475,2466266734841771506305476989477,297430878405763610013012518,3050428136091370625695795515943,2466237713242430244858865783336,2535592586705838537842948084266,2357267557714277038278685790765,25962752021863695313052503131984430,2436495720376259463441191572017,309521760131528172617110067,295011697718145550341771828,696981374102783336584288512231770889916982,26043228021892487421968038046601789,2495908377567178661045159596607,301056916859763688808911426,3763492480381408740881655829059,302266581756288516842918468,304684728327017044555895366,37192671561572673425992,33060294644287072670281,3050406367162458202950262493771,37193104116044647141968,2476152119350389026202514788945,25475914766627096899847910121706067,301058836456188620449813080,14273604063897564252413420498237526976251990629,24989077542822864908519858592584297,3773395991840173693417729036906,70456386216624323759461067773664432750,309521760131547963826410100,111946928757,372358007887384040822149751,43204940494870398008804077117526119033,2535602259293131199580342620794,115170382462,37783526090996810486399,2436495720376259463445487063680,461828554846790351815905922,3050356800613450082208637424260,59818018515166774244110451217749119624,30992789678531565930422283925426825,3783298311641415349487571767946,30830520495764186554687255288386188,4169522296563628091306930737807,30506011840789780536677421177148049,479948568225676996370371219,301058541254246842370396822,4288379048182891887777912722075,30506011848043778176238361639555741,297423793991242607867564714,101210690220,696982703249649478249851455884525466817198,479958604479581744309408460,400169500385016218778800845,70457359891139638563532955323616924368,110873776849,86177714898,696975387951878086046353748768250269405909,1709726168700643953528755985843582200517336,2535567194687464794944469766875,115168023260,309522350517465511801361131,3733781910583005487027845075692,24339961177118433040683979348939501,2535602258555153304059267814126,3119763659362643182769737044719,25475914766627096899847914417197814,25475914766627096899854511486964471,696982703574227489305465605738508566008568,2535607095586705433272448357113,24502240263406274219370601326875386,455783925748717205942375164,3733780710070000138491606799101,696981374102783355927101626065835537732350,691534197451419366315262964140858274222852,30550942821158120428293,1257898213499594034883698889480,227305210955793596409877257,3723877189608053071699988222730,101209379595,276871759909884336914338573,30830530399284500837703066202313486,3723878398533908688737902826256,116242879249,309522055369566930322854674,3763492480676610742045980365587,102283121429,2535602253535603077854476538646,2416716485631858351272060949272,115169989401,84567298843,3119749143249625618192473395996,2050247543801734959974629413662,85080734083956028483959120700346536736,25962752021863695313052498836362017,2535607095586705459660727423778,1393964742534457051088242456055160535749412,619653317740454399350414188670753913936295934185935681,301050571432061101766021997,301058098658470069819183984,6179641674089941262078271370136704575860826066596862006166,25962752060549764298616000473764760,253892933046530587658666959617190630304,51428197057961778446318201218866313368396649500166653998437347,20771524915209463215923507559404525,3783299521305122734857977959406,102821303279,696982703330828645146361929322973008729075,250275981903805104601928699,696979375635865440794415236090395400508413,1127142815515575346312610942052052258264063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2193702019370239678715703567866220791952950377930203058187153367447846144100275190103980175740043322095066366085225660081998734558678019035190659784989254024738555176696519719389281778416809122326002739939631094099050315626065829316749504400262498035560811306579323780163589992918815202384183101421754758456801464013284395595302729832697306169729919259169204220366123063036754978268837797720699161417710872713050128065795491845355392668049201517599506116263713749514359202705324877103449333965140901545366577472750505484639643988369005232220582493587538059959578748179509225165744952638982163276194589816327862541125962530283530832330115633917373061854342283728368119483860086653204047449589460587228976636623909050827628142524290068806728745750886897607424438644320898656727915143081073663447168533793730277923375831905524291056841931852574009358610254163311893849413078132034183673813951693760386291451472643342196765580066585317735591774050421427004131035892626990390685218634899663707007966321582134758791080490008791710249298250979696341117597982485797533284336656039983178848753937091337598320870877708416476414111355050299959927197871985779472325646242767338784938547719189442072075391183208440394890355007586717628894591510747341288347138112818760671155467344639886312431955044742010931179842321990361949586790152748890927469703760020362394140668701973503652801098938614493142785103204500053003735416854997091208817076022757144984510332493587594955584005901618018352248997130488936107378767122222306341906488815508789667379471240831561647698621567152833402274536625023616862746551914957914581339932456913463870756962351122878366350123256032767041710094438330630092787264824743495871709033326679588303345990352562310547613726186746798448192952864561867403654254259669282618491746235490707316295201316837696774400901785510721074787578348332801948441539951450251908108792978258498309378115916317233213534477297415327494101799736103777656159705129497948436837376782024195331449098455872168574826178174271620528646583974023314379463820111927603971468257843079683299242209336851041509974770703054415035907894254197370757264298793208886069581023083520121470341313318035399870599865016730962858316593467624186411734718998879833647933024111469883038574785606570767490375393040895356411602332041005581953638397165356330553849487997638350240271083448360278711506941136436314226080761054741880602313957418703482031657516712323856992636852427828667420964783742236989365717639509246397849456412029672647728337587031813802029415832590328142894479247752221525669999399514644889906805247844513524465339487974192886837289135359957685294086587317514221346853963062515268186773947205385716668126016059852332128371278556140751021083770701083553030271940391856827649464733181693656095495795026244195618195379887829311379407940923117982881561877438318436241973343321787599974901683855668441319048807103326387236674430899056891657629844216626589709407799330060244736901102930340919386045375857489695789459691070505230659138321089720345191461609148699500475515707961131315184151426795503170122529948885556159230697933477418228542994785939572329339387127751859655169407890453372439803156034224181592507152537127560781919486332501902814014907586255199904295941765363210364479800956621241545287024419600159643189879083178325899416838634538243140350191208906)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763492480381408725488492254256,3109780340941191465814249510115,25962752021863695313034906650449124,3763492480381300654490599134437,25962752021863695313032711385388265,111947453674,3179160593728676871368181159148,309521760167611944681116910,36749337333016075900148,3109852885197285618142229107957,257527470516024240295744758,114094019831,309522350517430315079472376,113020540153,86176994554,110873253115,3793203032468739777818263033086,571742174032912832430850755511723606807807,241814238730091270764696832,2535602258997712979467032630529,461828554846790343225611522,3793203032468739777816115025155,30506011840789780320504639868671236,2416716485041508486718147040517,1822468994867658184605565195527,22068053988433240810515013111551241,2436488466673677744486849549646,372366714822651027402134863,372367305118461386107786576,2773151323824055724554484061521,2466199027616526871086307972439,295005647150034184015811958,5397335743342004957008384139956039195459458423,3050483746679072898637832459725,388084079850297972158830030,6277721388705268962375270639410083604066342078480370800097,67797605706496000835523644320311875045,1897360154602034039918228174908136020013703814615233432873873994274891048557123048,305893801864919384413312490,3819512132756870635,34831632655246777521645,25475944477188039748974511996179950,3050424501049698372594478257648,111949288945,2466271563903663596975080740338,3624823851101936661010415195635,696981374102783355927101626065837685216757,83086648750900355681845256572353123831,5575850607916304217499872909700801660329793023]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 27744407757007183609486954073263479461606916985873197876643412359234146392689800596797467459545644552843215820732166469473206065901153867638847602175269283546619119601734194748592397389289849870427623354379276541930627742403837174142058202623428777097409574452186723150394896304756633534481367871475488075952218721741150336264332578353275959135706206729637659718192632424707409481252251975861815337777763810892074839291736184530038751598202865114472268921044904378214181645056693149049316540694868992366206510948257406321240779545643698215852791958956206178090851999783699527731763155564759453869314807947760059897701375132522779270483779328896717259413602102728118446146179949380511034245461801233617806383701997740414538682278006077259201792165575721939141243254774018891621270474236620498399933148129652912632157844573600075731493238606819924872482789227507428760985018483083191198007979417367378936733592240456569351053973528374821595684602909345315472541583143651505661213984192676543730414011964356743363988073952879091156094778922210463272380030856670453683652900477926832104177532779820227187145344127303104993911807125587948999677092819359867698628031967495345631209573301860019581278221098513833679679513178178804686537266642585791096654536730668919970398881748575039903118988291108121863330502131605987029456899110580684857743675557890695481918060278555997858767263783384112472879527791887450478673032162547764219841614334324990250217709413257931030651415513169560065237908069065429300399867332447259727170852371554999878321752195077571376939057679561912617352120062168510747395778819707394357409269945233811608604025954654587475552948542365319338050586158801645160096578394506552797983057456649113581466659448650099268953197370020070791091383667535497799573588112519823030132412281548169338005934571455194502247675864708677364293110631074695048953070186187376284183136801369592150347455518414307775126416915018825441756445871500886554074028665791933936451791563530887395228221326653694844041539731325264352341022123636917094275333407822380652242631416085150765754658114870224668400972732592115904653704762525003655178561889605019146300039142456037060069612932116881545295286325903324975876218853466524328772214412771183128585373344464565065410076237266239880227638928955458526937554923213413090612239975366217601307478736094122593919341216956648812049017997773211949647839137721032215362494048390140755200417003462615136611716295832652682456421375008645039881857203875303635244272690805435726253553292868891433780024076969051223903788424869367354554576696488572900743759283888541688580666168671748463877147066374060678274532135083315928335887275361439871966791621708393962349317504284411078694928527387683701846349059013890475993659559014241502412564417369081701805329452743472814875427749063433681657722763359297758548716007549322911901075521369180015913705584462900736788155435393088310690865082851865536454275431179176368766179801718599770186596335830156110959572213859181973145453677582833569782)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [680645824944624516937202231289189549872640,489630011036498777707058692,84414172439912836946840642786059261447,3723878399124258614864468776458,32470161148251430589965,2228553225847625515833628431887,84415795448678549124518348053125010962,454574999821002989960435220,379620269776376397172643349,3783299521304906568672933287448,85080896283817780883480220993607144985,5709671402691565407028321741493552573827749406,116241962528,114096772641,2436495720376259463439580763683,23909826915584906827301,28337117550869238257191,295011108088938300936132136,33649779844097590302250,35420667275173707650604,36601258895891119216174,23909718829193849738802,696981373615926245292694270235690526578227,383168100815253521239532163320635263188547134939371060,34684040540910610683446,33059484033738884519480,5709682307679747054022420303005066806410253888,32321614270791040505410,3783299521305050712448312383043,696982703574217576106217629400512584259141,256314707179050564649096774,275657520292891222070826567,83086648750900355681845256565642008137,25962752021863695313034906650056266,24339961183164980600127593654916683,696970071039894946381681397786508253992524,696982703574187872805471228394173193688653,2436488466673677744489534002766,37191554706249824998992,34240472037204135482962,102822352468,3773395996563116707419159270997,3763492480676610709047746139734,32026394321216353146456,470287197922664710911759962,459410703171527897864083036,696982703330719667736835830295285886096991,680637185043761743939122031412482794526304,28272909928323850614704193576543413206749373900665341940830859634167682661,28272977316672187996761174059871381489898832228620988895525175208105645671,28272977344649984174100171068078086761799659919493563777053008037051537000,28272788574005641654929272413654901090749797324243879314449761760850646633,28272977343003475182307847176569520078061923999513808513805405216113596010,3451282953649171551003496818706343095797920652144632688266422554891883,3451251682433963015520360987681280875231030244759098300894998485702252,28272802093476106630625425257451877885749846378168687232064631637829654125,231611678321573298295179440313921903358961263524934249225087817126135605925486,28272653787438149969428336196747716165966247201716500450658859529920747119,28272963859735917684487757579442814269173636156177455284094232629334513268,231611677903628299147425217400206585798633211403851279818137704399492884108917,28272909944782110603455175715734781223220164973584011697123560584040060534,231611678321573300102788568702702876533395797483086379316041257399464662308471,28272909946426007683281719030523681519162711931526097297868273341036926584,3451269786800914682903080555858721245130927905100982978070997431129723,391706724409732243803739772,28272909928323851129634668659779783739728425233489439555063316318034237054,3763492480381408751883483223680,20203716526246517828588604154877569,32174472690159508330115,34535655966783267247748,34535655962384952006277,29517529023204852635271,30108185121534821668488,36750039967126250624649,36750112020318482077322,31436639013189729228427,340930363327552033328273036,442483380261475680100226701,336094070185633119124133518,319167042423477278177629839,355439244482730615270086288,423138205676134613663028881,2505817944724565500779637282451,406215605402765844656952980,25475964284228668315065507451934357,257528946796054668970464918,297422908529495076428682903,308303240906033340366493336,279289906697023172663088793,297423793973223807016081051,1257898213499540007081870235292,1257898213499503969488221247133,3723878398533908715125376587422,3763491271455481050856539723423,3783298311641415378067089462944,236630168396478300677392952305434891937,493256788495342665231177378,493257378863210619048629923,483583611051007752809289380,4090253029095270880087980480166,4090301396164705704361229620904,4209126711137056274081923864234,115168220843,113023030956,104430278317,105504216750,105504413359,475112864947218479671547569,475123491568991181428037299,106580186804,484794307758040261008234166,484794898125908214825686712,108727867065,489619974782594029768021691,109799380668,109798790845,109800363710,3451258265255759402188640162215927085013577070678013875295851101198015,3451258265255759402188640162215927085013497842515499610958257557247680,3451258265255759402188640162215927085013359193231099648367468855334593,3451258265255759402188640162215927085500374708206282531554983518049986,3451258265255759402188640162215927085013299753967947922234352454702787,3451258265255759402188640162215927085013438421393613912705062399284932,3451258265255759402188640162215927085013458228434242478789460785272517,3451258265255759402188640162215928415215148323609795525536777829258950,3451258265255759402188640162215927085013299753967947922234352454571719,3451258265255759402188640162215927085013379000271728214451867241322184,3451258265255759402188640162215927085013299753970456715459376755152585,28272707725433039031769971061953139869043242611278813745615391660837344971,28272707708976788255024716397696791571900481689499561075851014497902171852,28272707708975181022729340208872934578103331682150183671140754153744537294,3451268141497322732863353432120143557529219549878966180821299407263439,28272896454932736430175769983988564101802061101195859900868586675715348176,28272707708975181022729340208872874680430979974079045846378524853951796945,30255578934535570724562,34682797512225863112403,4863953572553266902,4863988756925355737,421287737797594343250045477400070337428165021010487084943857325788,421287737797594343249822410057722784428388246450515744550385260255,421287737797594343250045477399404668744973173187173136156650280674,309522645737428285192541924,37783417951811477477094,32470161148247404025576,1198451700629332496592531134188,4169536812676645655879899420397,2416677798529620899475105158895,28272653759460354184515951607765844789796805324326168303034507977314178800,290167876593017188353742577,4169536812676645587701587547890,2080038451905889861829583647234448985888500,28272141500726418308336619936834799828483328940164904246591459769651205880,305893801810869576514279162,291385954105665107338073851,3451251682433963015520360987681280876042554409872393627823469976000255,2416750342639167902335458449153,28272411106775509852117179882916380649331540244242174254579799943214962435,302264220284781501363099396,30506962616218127946426125511300870,2416735833167861145145346496263,2416739461273719756116578146060,34240472021809630517006,30911630250966687422592375340832528,3763492480381300689674971223825,15543085424699097535989473044604898628834371354813362651177023669095427923492924299026,25680461966938727683860,249913038346299138246847887147439757080,1897349296995267508197848592732656990231671400790645987239630377057958854013654810,2416739461273719753907621893917,27156778182317086840607,478748793378407555699513120,2129510768264001333967905724193,3724005336778040008708385937186,291386249379627078609573668,2060145019929785945975989376805,2416739461273719729718365951782,388084079814264776556418855,2436488466673677744489534297898,34978377824552296486699,28272909928325458165758642265472212636754976133711749509656402930620077869,696981374102783355927101626065837685741358,277154422952952319775224271699651991346,2535592586705496226894852921139,11240523010584980763852367201147387585653806901,691530869837734347137122296118617169336119,680631864886295929437690558272178448930617,3763492480676610673863373526842,443691420259010822885676859,2535573241531253212169137592124,2387020430027524740010880538433,10304702164988674459872449950357314,3842681951956134581177951196996,284123838835811646958573381,30911650058007315988683370796586822,696982703574019447670754703232795560810311,309518217960342649125508936,30830530399283615123716574652307274,24989077562165678022353925388539723,85080734083966908521169726188792747853,2387020430027524740010880669518,279289906678997778231400272,680636517184281176642360187802761217316690,231605383173950818782040710094473805525339161626229915509911341987331237648213,3451189148037892859906565249392166224886955357090230509611107212498776,3921925832277013384419533461338,82955769693,3451263204983724293111862699976872412138802108027961060642260757419871,37783490024808610928481,10304672454427731070294098092791650,309522350535433726526887779,81091102450450547264581125134820906853,3723985993964926174641591162726,3109858921414632362678089488232,26043881727984345999176293940336494,317309547632615659758158690172641915485339541842368371,3050424501049698372588841572213,2832520458062155433599218325367,26043881727981984815934859117729661,1125473186273193690495435806302118689965776031868655490,9612937585880030404177053209725538007038655396531092526986,960849642022646730094414071069089102825665686776518556,291384773153545293903959966,3451256621960987091125248178334279740156306741952956412540694224607136,4107742508908418977,2436553755900015493231129434018,231609579934539694843424904087607120706880239178668331543627583165481696532387,295011108088942715088803748,159526183382859106899611762777817356199,2228552016921805903403476981673,3451225351548708127367870394487938499620727885021762635596485191178154,2228535091960079097015898347436,2238416850724183394544560215981,37045314008291889780655,256320610695527928066381745,2297896001934901052658784933810,295012731672674566862411699,32911838036754411624372,2416724951802412882353000191925,1897351107019590012490419098651215134607532044431798874316441379566189260997826495,85080409585200949090504828480282990536,1897334820996059390161787024892120328664200565265096963858157438755651724703602635,36455018197933184128973,421298785790905728413972352108271025901045210498845744203883255759,34831632655242214119377,27009258248725089687510,28272882978252621215058023647871503234238412280972879763925468696701999068,231611346889464004344057816919983799667244354808737624955888770677606677125085,5149876400598238099986407676095531736466184503417579566623250226419683,297428959638095568348846054,2357267556533577324573147830247,24989077512599129068293971209983976,2535592586705766480249178593257,295010370201167567220512746,696979375635865440794415236090394057906156,25962752060549764262578405214033902,295010370129103360006690800,3109856503562993133419739551729,2228552017806835285577062619122,290168320341799025710209012,27156489905753658497015,37192905966481298561017,15543055800921392423540633123322906619429654016118672370687448000784989954460431587326,1897367389840521646486275465760987424550753663028689995521188431501382150214031359]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3360173061347904518190746597805824050194606883278560486087474709514515323814174586177665202440088715137297194506157590649457507621579326926361646564417579728731709380794573509200080109552768572743413473070688154538367981441529065240922282963205632335716641161144707228513138344632462239882897445942054616650526389710370203167395991193709503242509948958721450004235875656971806774163640748181350993809300275200229225183006943528984655662301029960602485507692375432664617555512706998060135981019816564535176651958707056452276649988779176879828760518330673308737529019151000810233507180002377958472796952765058323812161746872138944641553844276053326879328695171343188424228541138152847848891646844355775957630643995151102190853621280943296159308743310094369633004169947027511775245360365006561063982274357410102403239747430168980950637765429587309946745811211250707406974696330191764645892201514748093542187294619501178344183080613910448055514567321341289927649728482912379318377273049141603692989864358021006646579679578716609746480570595252012882390672928057366084717762608412320290123594556220494614774447238842074558480458881210447953804638632642163734032677216084096733051776525473619074785696990963174719351610602142190799199300047540653618740547951090061141573683614522242909877839444877991698826828818761617490223384912430899570557497009430611990612278972862797088001142317483177071190231815082766039697700653923508682706339202714117353583084027683971568748254028849412576918384784782795189237719050886703757518548111323554228889175350074285047115435302007265966617207815890910990032314869875124417575409835243792005438420298583962144315149232625374161126924862937691749757016961030647605168062059445068047432651129820659095508995945330493220570889850536452198238500308492053310768801146436989339593896598789479553144098365659828663787536048509203001821587817166352121469463182710342265414865716969034844791110711950039412588610806139291181459377376980465495398557499004859389803225655106282289817817752147148890379569133295424195326593376499280450623632839799158021449309258374565864497329279328814756796303149177034328341200620315121317053796993546809337892612214860476895841820457002377948155107966950988130034448898626381325112233216248294826091566133864047608873612168287754451057185106794271014405267912140861997799615274321150136659428259152494511967506092293103814265746802361235023869879999866820097085922950337049652582709170404258252434296210393333044883633011538075625358214688832848972593844882869072286606886736024916080604314236721724495882849468125389240377023854506228388913660820212307020578058426821200917521369299409459047820859510169942150604836038243638434955925859007029148177959836815159730718966572706653190599379294589215616366504614054573489079530431022424116760339386017306389710687458272457299646453183886301263015292911916048428372373976156477180378559734648588937314049003770985994847521345193046971051394112946904631192152382378128454659131143077129136259343781137106324569310680549376594962354902135496272607929819007882396688371185444689813885561514090495994483476085023544825988146315835910309720664968200407673365707165080843682388212075220441623884966236491436298378609022054298713012780940336961609944152253857266991327388390424013068516155776048702583522107120831208174134458526061623614789938637138999863283018293788062575522417232648577802652140261313368499762177604352539090067383685044010513385660170989620480347761375819076765739908982772611163792596823597919900246754335629654811020558449930589366792605416186328773810872965953161772803482653469351986546040086892921208674556693675175165696113550062308018209694495841259947257703248233794159129075892134485002938628378616701985753779971537404283314227930852259371509693178867975574642735570792013949510183362697811439534149097163823288862348362632860132072851324006940601754033665388114144954671776977987865423188068111325491909365444424725588014835194016318124)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [259947093583189105867266051,15543159555159569864086585755054887948977391519738361813975367842258338581266075916292,276876482852898333780482053,362693684952231313743910919,461828554846816746537981961,290175845820747581702445066,301058541308287839143499799,229723062631075845329590298,301050571432054504695732251,28272141500726418308354578868954321963542215819389321932336991870349907999,2436487257009826217531498338337,231611678321588103015086941287090465754744821155173189483843013952910147360804,3050424501049698372593137063974,28272909951362521355245337157033201446267566162788207159301747470677481515,3050424501049698372587767830574,18243686561005654557808087485114705637470836787,388084079850297963568535604,3773395991840137655824617052213,3423140386208716857,3763488853161210035830299433021,1897362869141571839421935602795245373568719339408524408153287291918301966185699395,28272653800602989897020114029125240607471221822879648477224389833127270468,28272909946427615160776381757889750405777515547909525420920086355477174342,261155133526676654541412425,23204334450932379557535878146889804,28272909951365735231333855137539607648829304458231210668682326099554113614,2535592586410672580881959852111,3723877189608053051911195859025,1897362869031346125453496403973522356825312512024697444753792903891461858494158930,309521760167585557207357523,28272909956299035027208955283498108993939617677736414756202487060723308630,35273525729731649312855,696982698705854903084097495608044758767704,2297859734160186512994514540633,1897361059227111056912326464416624774577104461734515946611884576160858082918176859,295010812923025336249751644,1393961417436008766705761641601685162563679,3050435381382074904257051629664,2466267935355065087440246282338,25962752060549764298615998326020197,1897361958441785164376355085905874113079259937219805836016117367548828989617772647,28272141500726418308321651602217647712499930958395816295067459685834987625,44214974365898902536844484252674918008472383723628,2416735833167915194939288623217,20528215254729396253992505972136050,305895130138592277502957683,222468326869545973668157556,64481527938966921497869624522338571712732813491945415402264710,2535602259293131206177143953543,309521760131583148199024777,3050406367162404153156858976394,1897362869031346128745509854893596310012786881824167651583800115422748873919469708,3050387024349290319090063022227,3050387024349290319090063153301,2535602259293131225964594632854,36306507388855183972506,301058097577522590191425691,2416724952687964710671736805532,2436557382677474330519436204189,25962128096456822802563099775244448,2535592584787124941598610725026,1897349296553420942269916708092014565117117396903559910549715585827749404708608165,24339961183164980600127596876306598,231612119898528242027747494981952719654843702688238023594772457816295476730024,28272909951355892637727067165227700152275083704753752170356082146025052336,3451282953046373613003792333890112868300299116411385030878605564352689,2466271568626570575564973414578,302264220284781517201021107,28272909951362521355245337156988523724644622133026166262694760513883510966,28272909951362521355245337156988523724644622063683388404531814605795006651,2535573241236087292592080787644,188755243625473333767035448267299756221,231611678348552992824627062969875751250606116362783316568969432838928455866560,3451282953047182782622721820921450649980844799872254061246748682524866,3525934928721257509079556954307,2228552017807249618943145875652,290175256731939311361464518,362686601186334227162306760,3451282950837373252551417795612181703934967766987908046709904220002506,28272909900349067936710496617202280631705159444006940572814664862614853838,231611678213728570291796527635550545919054736313890857677932447566557915551955,84415795567531677508404396564602951893,281713809660911340265543894,4413800345921788123,2228552016921805903403476588765,282916093842033505268504798,295005647204103770776639711,74445774203715786664649797383481399524,36749301299813494135014,257528356446190115056556267,291385954159734693022898412,227304768017763046341253358,3723878398533872664338930374896,37783490022612004641011,3763492480380868238557358758132,28272963866321753029157815202474582361019243269865183440840792368374782198,19959713518990767974763075358464248,3179184781248305345582339823866,1897358344025342620608676897241779343005753643450490748320018353716430500623980798,478752777568851908727478528,281709381649664939238496514,1043086268305198439381707561304709881252075114856326677479072525771684408121687972949379160325,223678285904993688700590342,2060175245436675758910058469642,3451258266662247029702372175084618716405050484914667442137955499940108,36601078573765005842702,243021246520722781740603664,17039478995369703307360029944954040789497190677,33797822254624552360223,276871759909884328860096800,299847400960540079474612514,3783414369405650210800288078115,4169536812676051048777758054692,37634654943364911503653,299849023337181873363261734,189996903946144450894823590656993676502179217965979086383286006058370043168792675451476266,362693684952237913229596972,30506001937269170547213320898517293,304676020346983128644852026,227305210955804592599898428,247857539806734889492552002,27585225980556892053241351174396227,37192960029470452226373,1897366486981738947886346065763643293341866440994299081368281147712261294334056783,3050406367162404153155515980112,28272909931616466667390864651128958876146557386681474507166054570899446098,83084944741267384262372136243547478360,304682366351142062699190618,3060255481682175350000681490779,1897325773413898503065285121908312617129964019112576901968971650626859977105906012,462827223952971180708198270184322293995869,37193104116061560674657,37192095100820371839331,37193104045675904997734,231611567758808976835999907708834317121962484703325085779771564623201276696935,232140323001611659456944489,232136190930939148516465002,421287737797594343250268484851389001262253088795162715197197949291,3451189148037892859906199427946151458441205396554343599841743031671151,3451256622161927906443583525442226202356423641954388297958794422819185,29518339688731844581746,37783417916627104864627,37783417958408547637620,28272141500726418308321651602217598708516024353794787886864471860511676789,47815762257045511870838,231611346997318608388455521906461460317762640854949914716934465610609782593911,442483380261466868974721400,3763492480381030368143943833977,276876482798848542256011642,295004614078322860752017787,297430878387744801109088636,284131661318247369256573316,291385954105702490733386119,3763491271455210764510153841032,3763492480381156468933510470026,28272909931614056260324476165760258312440848359091593467208114921241221515,259946208121428378947197326,279289021235282238562310543,291384329711228145885452690,28272909946423597276215330545154980955457002903936216257910333691378702743,302264662988605082016061848,454574999820965605759785369,411053227052551430178740636,10385831779219303918541490603071901,231610242556102296446584362628322159986271001517405013464472549757643958688158,3451279660431228175666262652328058377716545101535546681449153375410591,231612230366909707463617965112066487573960525211472650384681414374674492987808,3525804362518949643505245526435,231610021646314121180506278109084145786818696848123598950943101109269884737956,85080084541732907532316037178484758950,28272788546028849961074309606212395634887981189027323631833870811193055655,4090256657200985375872209492394,10304553583165017636569135665093035,84416120135602933226433380251287198124,83084944444127921073936835725778917805,10385792185693475230774514389129646,231609800642101945447650355043945866266994265400905317824021212140133651225007,5274040587752291319977939710024112,9087618921352024811390322480585137,84415876746671973370733302711711668658,85080896432395979681468193672747456947,696982703574187865550587442567150872992180,84416120006802767036113277992681085365,2270449032992933756500091496311779233274294,236630168396478300087043061359214991799,70456386216586847059251190246918003128,59819560017913150879960194246011722171,85080409288071160260177547784528468412,1043084775849733057736851762633272603986463411194475176264269984902856506392028490809686268349,2227044420476902056935878351458190743509438,117291216067192361789714343874511674757127967283647,116934137487897351262507282848648161171273465895360,299841940706200692998150593,305890702577699229794441666,299849172784728667197675971,3179183572322485750752964516292,9317956058758073430759218042018397655946250032988809206219,2535602256193681858647042824652,2535607095586705494857716996557,127328773829574449497570355302192810168402047422973232222424425885883795798047917790206459,2228556853510383960072208816639]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 43179806474736644375377207691327852409506072403606933817341502187111064428128346804584865285333182373167569200128016112776910721473844199967468136644309031864704747913472593162232017923583108286246579192219542534033191359003085256945451382911508326562034766537529716048506674524257266015365491302669950108951234503484269509189537653520225793252421867849367187431325691637542152697712973686805429145620319881310129343532932178970664861999952633705748762397340135742141526043325388661718523013161351471219167145191120703134716954838650534820202593979274621227815625234400442493031943314086812835518013115059389071117585922312384788408120094481602138061384346287818633690006590339376112100138824412409564678217067613231748321731729994050403057241465632065900141580840961144221802852034248159117961489219815400393261097484556805045384495296277457813523480143357737900196236840803591863921847733968456205147980027748188750814804445206926570068905848917848193484190995739514983158653494740867657508113510463755289295686940105469020695540041285720198955644007806553603016423707183486379386350929901349967089447432673839806194187374027690703338104589886079134470769034984669339632055468610003971157736302955598626214559441448003586738211551313859411770182191300427037074130848762500548203324297482904064225437177465210461780343021380244823483732817461332241547627422326201547104104283398637529557911847055235103665503193525146957369565319608666352715448772134674504322409071696579525757027467699164681332661501216589424531846489919970323095303327545423945946264194662691775658784068207583963301048882580282031065047885395412821489508017324418262214854151746078481423642015778365325640720918863761113533488980327120904071905587134910541353481480568486739545947059480194110901843768966950615898295493089576294671618076394263799751083473373731319317424547240821663651317909276472588641795363669285944155402555095733477239087714394908899052645915143252466714893123582316805686763941142976951864476743534768847396284214543312383361149350828186147919992751840995840518188774406468519427829020071664902010947012605339341352509454470191206758955094309389406698088511468465514638090317198555184008680816911396911672424481635280361206507314333805152024476639926872878436534997638117671274381849659661283680795523538172771917501856957082177489670695955319948564639727221677010836329630923838135822612639249668861151409080417749248716701027398468190188580328502499792475961598346657619025742917004180904457148170326591387572420701324207566109971366901508051369744147900322685150242590930956732814199103084634230983540720833031819485689805902088991948151374344481873050990637209532358741340378752350462540200893915607332760973957626851705704498594774444600994642452341721578636725835675176624683861107450899412060102047604240563033481376294124254763583668515659869063891224379515598670752185491366849531951285793350833007572292364745986224590916093337518136516015051476765218058811072060465440301593650410520260409207701855645080676119994330348418838622159721001012316733279757181701431851186082866338038098216447023634628862341770277132853308327781633999005346385629271398353536011622030489503004905717309722932296667254247250134794173968713935031297065165025711695140297403306338119481563175702629585235159091947871136474187397937514352875128705919958453531646089225111604766253401436358344331706244162046646722873395859472410277291862398870184869390684255992541020163834242095903319592957736024694448650342996263507934321208036814973674737903577687894620346460122160028062433327315490155561301598994914945379222520307306749180556194755812921560182442760976810752139726174964779599127701918793613644)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1881890118967272017599482239512,3179184782133857213492353767963,304684726615644788108597788,1897349297326200830499255326598493910481882679591938386324469316065277275759090210,299849023337186271409773091,461828554846755163417287204,1897362865496950968164356401541451002821989673618417104522359240720135640833235493,2228535090779487476296339364391,3109858921414632362679431141928,37340497948865331534377,3783299521305050677263940295210,280504588657422124186737195,272040926085408733606451756,1897366486429653160038845769200542666677289009400562701488769825329013426823633456,3451289536470967937671775993240989305580328828779148300076486468475442,28272586346428846331275847411079123602412275047336924667699967594173569587,139587679539010991618061380283449617961382667721270,231612120100754164279045936598133189201922854710240269444933975557219496139342,309521759915322405422930511,430393531643407235837729361,3109858921414632362678894795346,4288379048182891887777912199764,1350389322679107626046644106750268573063772,2436487257009934310518014188126,28336937351888429029984,296213834703536110908840546,3070244840157482172887079787109,3783299521304618261330163112550,31288920899224704031336,3451256619550040574333025674429076535505461447208233847119709870660201,231608143926412719953671494219264563261303241977230534839547622996937184549483,253901135869125508853242478,475121129304775871720659567,37340209683300512242289,36601583168240442186359,4169484819863274087598871452282,227304768017760847317998203,6899417273075802372684454641031615083691179691553872775078061825588380506638847504068483754583619605397674622,10304702164988674333771660383984255,2387025266911683102404143880832,276871169560024181851691649,2505885649293406934004113480322,309522350283243135798516355,3050424501049752422387882269316,4107678716832422534,36601799402618561010313,32322569069099636365962,33059411971728812841615,3819448340680710801,36602375751213967776403,22433835080338885352085,290175255597014609049983638,2047303560868891409645643513775436011084441,22433835009961551174299,270825949751560991858006685,23319422911065019685535,1897325773413898503065285121908312617263768490303760640818185960262750146141788832,291385954105731089848113827,2832519253416520878227651762853,309522645665377289028508326,24339961183164980852353369560455848,20771653681523959663336487344151211,46773628005604124896129375003566685446248291572398,28272909954657346947742864343247551971351577602294514465490858716639435441,231611678024987552062496873394699425567964949739151117195435832076819703962295,309521760077484977357626040,2535592584787088904016773520083,231611678321573300103352539035093776669674620695258251266634682521101610162901,25962128096456822802563097896196869,28272909933255342507193800335523154500680771541628466004381213952115645195,297422760703314519340653325,28272909951360110948178948671619888503129054418884423854811073281424530193,2466199027616472814692344634130,85078462147038648756967722251363064597,1822452069906255648387078724375,1897362869031184365771083093068365869321477451102143877983474355965901047579712281,494463942418609938515958554,225993748123297664182642430146966756123,3793203037191682791815397776157,1355845140529606680952472286009100484778807,304684285785520993186749275,279289021235262444668558173,84413847951072157462230217870389255010,421299188211974795469459446143333579285691577452626370732257352547,2505817944576991548189960870756,483584496656866072398338918,301050276284162521898818410,3451189148037892859902545361598827966617911409563570565697029276015467,4238861446611476676781947231084,77050190701,3842681952546502449131768650606,15543196574249036137655589053896669737581130492331439119372938791127652504720154991477,5709682305019586834908311298519078587547851648,309521760077504764539870085,696982703249530608200343450352898255690630,2079960525695456534581293456264,309522350535468914121022346,3763492480380958365525756189579,696982698705854903084097495614643439475597,309522350535444721643166615,309522350535468915193944984,766317930674529263116674443789800446461405322864335822,379621155184060937577798608,2535602259293131190792571591633,10304702140805435124605454154832851,28272909946426007683281719030523681519162711931526097297868273341036927958,2816295222261094764899680951379689859073767784916771607632192975741644279715830764,28272963785682186440232970556502493747621948369666566870487845713501068287]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 537047359678159718920235582520016837238199198850135071294710861797526343218134576078768200874107184268492089193384375420492382916574284417756689615060522397632665280841019303850664596557155392323345202691200944804027398219122624028810698802897536010142973141832555116861841924770327843505480983038792525539315689394249207869549898424449226741814500310744585028715290011505051947657869811865876612064478039191734500709339442575918569950834658857777451444080438759003969099323957888156822423050361803069081176550219564472587788955544393677348805107643784422671322386737462382161594460752474857013116147130679454474255342295970467328329046306394515072312537086132492664853515026230060424641152387796725375658494944570559972634874765120694499704501575700646571120303171236700178055932965001317327388808588770471064462992886794596662090677744101454653689015804120842564300623166365044031338253062237001585250746248491740994305795891411763585588859366874751666457634888817740880596483850173163694011919261833246389340750968069086538913189839915938995742686487388802726398366697975890667734480028942502257199797144045082569709890758396182109184665342926675613133622544188686643341247384619882861808440838676352368041906976342446338125151426728398044292104146771055113280161436533022500805702742623706371958189510486188998206314697169871926980938729249965016531683017406494032092802916527044730689437692509119383086072202318155737321430058587337445869848606697923584615774670599159445655821706683893264145910164627874835315271710009181578343296904578490067311831398921555859013507487498659290074286192448534265744276075456478415052071259469304363914103499599785947526394783384429902261616695907860984815443729049233812322699952452943852830511392478649991030665077272309704035501541875471391121399368119303564076364638397289015155258574888400644233390482399691089632444174927463168422293590030055475598698913013086092369232822911684766392024386975171035094653061795205163265605231400011318821683240059857584719670037203253566311374007314833632294744426166889526964600094459495488671947113587898424051003385418021998304689133634066696161667344358222685192229707681497083251323752308254004895829364815971766170518020138253959024846881761096886544801944279291920341549137769788075561713989230611000462672819154826885989473862273280058287349412357221118715519479837750753381039570951134017242688146085470844869070345772730981227708818008151151024629528738870262515945859064456421405731934170565784839412194006616255894231988169297777410268630607968570427950434234525989050616233355458656917279738711936411276202832604702275813197122732527056658943276342084396591070276338875837697168402792595844656984330301338943196145937088196039631509251020085592934921929158639457712306848284297145404079304003334525342323262811290573129853255236557067968279059359727670606245836468494091210052976255384973295093018834425894482434857527304454307678912200422801368112167944909059389699963521228049618962392474280214779342583484901560346145272737165622653761538597071430898427903609424860345101483592930787185042187397487888286883592472719675895605384897985282856814603255740554827486216685363027517925672032317737762792123039581755342957086161812497722438964271557582226579679142352664700140813697651046147647464678227933268049791603650045130561951347312977901)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309522350427345129734839328,6277676489913379300383067199487446200935597333618763340934,2495882988353971291363987037323,2387020430027470696815352224908,461828554846766162560097422,1747775317402283200554601264791981019765907,2693850619857224027070871641237,1897362863067482330909131709954550493520875591221638236302316404774347459542817943,3723878398533872686337485446298,309522645737417289002294427,696982698705854903084097495614638875647135,3109815400085126236027799542944,3109815400085126236027799641249,3119687488328099291270843735202,3783299521305122741461758975141,3119711666549271614484414110886,2466271568626570575566047321255,295010370147117773816503465,102809328795260567059844127687440644204850637640807247212808605595151509320906378785857592115861789866,28883300214535330769677722660805803,3109912123743038355689201900716,15542922378581501290056842746357305940566503925509591108780995755448787210365047020719,3525783811222792113366019251376,127329563157396589050712976077820626550873129093692364966083833624203408990115663741099187,28272963864675645943629798000528950143877921934032798257758285890105810100,30992789678531417924047163402198197,231612120087262679042997976432810427842110354929053821065133305402516902943927,15542774161088553840314512694797537900658863024584282992450293558540623180628947508409,43401632217767102988249647407136364062855207179906605685177111981240491194,42959920451572506905853823031950634433898336205687700945646710430917336251,44285055750156295153041296157507823320768949128344415164237915081886801084,45058051340996838297233988814082850171447043334446324746771702252727344318,43732916042413050050046515688525661284576430411789610528180497601757879487,44285055750156295153041296157507823320772519129563241452593499539661823168,42959920451572506905853823031950634433901906206906527234002294888692358337,43401632217767102988249647407136364062858777181125431973532696439015513282,45168479282545487317832944907879282578682691076782224643298718182533110979,43843343983961699070645471782322093691812078154125510424707513531563646148,43732916042413050050046515688525661284576673909658085210322329889345543365,69998431920182184644796521778598122231881354443497335187374350505369196326157019499352624941704092870,19489294636438305747768312520486366183469417995123738932033794651043075121878977944775,15542774161088553840314512694797537902120543067879432611630680508748895001297488583880,231605383173950818781770954948627023457707969383405877184442075040777481133261,15542774161088553840314512694797537902121078351105059233617873607600198680721139899598,5338490727833624273687318809634480138169881719676815402848450715753679,203426817780340046838470425966030798188075538483927995783294330540421438416821746147728592,15542774161088553840314512694797576815333235380830360848421037769245307498544631061713,37340209683285479627988,15542774161088553840314512694797537903947420158100534589194978466085561138107954437334,56375556011562765327575,3723877189607782855722345995480,1897349293682024832917480363089219680602449644808359086199144210348035392429104345,231605383173950818782016190165819951227377523962283487564474741062364113411294,30505942512520507732433790361705695,696982703249372151875314921671114097695970,28558900526089675608296524681813220,127326405927637433059856487995781651191492690615163448986588494380238028228432424211782887,2416686261453242200233012403435,19878583880573357099700322149080305,2436557382677474330519436303602,3179183572322215534766731336948,2139382853850607218198875577589,2228553225847157128277437029622,3723877189608089100496201882871,297429254335577019732663544,85080896283817785163665322033730821369,2466273990020326920764349259002,19960198792695831695346800077249787,2466271563903627561578576092412,31732093114755835895037,2386991416988733892787251748095,2416724952245188803124070227200,4040782583748739252703300099333,213351479115639299944514897552012352779,15543055771068523561161954192642335090065962841012375534574874282761698087218913385741,20771693319791555742423152992591118,359164673916614238786727704840782591523324544238596191072234109527047417306384,1822468996195931855299094813970,231610794493575883288835742653076740801981140367503298172404982422619939052820,18255842529252478087832706872778012,13782557515394930856921111086238537110953368861,3549170796561997086,2535607091896906265157354626335,2129479336930903436314551295265,31879288760580645821734,28272909951362521355245337156988523725974174835531626533703152514851314986,231609027349945109145811741991560180550966009485769334083353297856180808850731,28272909951362521355245337156988556399727701523439608852680061640783600942,309522350427382523064327472,32579693945999498969551950215085988153411868311543439566682273998323195185,15542774161088553840314512694797537902120810758498889421134433620940650388877619371315,1897361958441785164376354963306229747681819816558725661180069093380718398458993973,1897311298961005109108584827842187801076615223262878101089735291743153287364779320,631603954388920033909855359428586725711161,127329866736459943312678022613231032847869967897906316885120439880517915567503986778348865,15542774161088553840314512694797537894081035122815727355958656609929857613923547749699,127326405927637433059856487995781749271208767712093676411961420817143061430092904360648006,33059303885337755950411,5351970701167199593584652317177989952613779071548524329876630989315406,1881890118967272017603240435023,304685908125993219816987990,304685907621590061551492440,304675872592813963555413338,31254558647415710722364477089528799266544825390105551636446653805128752475,227305063381841007807864158,15542774161088553840314512694797537896273287578812081733264186277446325269415558520160,15543196574249036137655589254960105654561912417313728953500746263183851709584555548001,30830530399284500387288126004829538,36749301304219057397091,3050424501049752415786249100644,28272909938199288365697818314886541249884611366433290392390922655180954983,20121962888672446874397580663233896,2139382854588404916952391392617,31436548934595548847467,28272909944773874408442242996607823423375234387328268978830154693598420343,299844891680750355571580281,2456268906358843221427883908475,15543137288699125748917197211270385101279721423973834178091794701791926589950365441405,15543174386494782589989271287957955586178005367442050817650011955462843771961417833855,5709671416650406791040807536913847425306729858,18094048757777163173572500498161027,259945322245334287285591428,30992789678531565876379096182627717,1897311298961005107462477497093929415131252688638891765744234373381403598105517447,127329866632712037956829438204518159650291157319143975987548273913185778512677178678091150,15543055790065884057542239802363126773768858004580627648442810507624014941829564112274,270825949499359412725259667,252571494337902819915676777259990654357,28272141500726418308321652698566894051698735239881571718331600780848962966,28272909946426007683281719030568293906571856405991437308514170291814309273,3451278006087506276000572203746832855939691880553077401526998870171035,31436548886215157980579,1862084288445315304944275398055,252573441568105699873661650736127024553,3783299521305122723869572930987,855685300840716469000002795304833154886673430782266796730196652330502778268466517212764382143218099101107,22716853391916786698027702912458164,696981373615767788967665741560503438679479,696982703574217560394166525177855936830907,8544730459006614336523012912426549985523721903708523404607019776761879020128158548195780637957571,3763492480381156550302202994116,20122368936631224314107737525558725,257528356446190115055902150,231609579934513365163471634829919491560375027303944429875138820682408806227404,1897345678823412161076737441811878249308270186257896551332762911821751815878647245,28272586346428846331275845218380641810393250145997911333399985836615179728,297423793973223808626892241,297422760919513692418055635,127328955902895574921592766993112320494959816290808445662126429588850668639186136776220120,1043057917359205851626344349663089996640381469104667992974225259071446417385911366465864277465,15542774161088553840314512694822102735048256354103502991550222585227813434941647035877,2456294297195670428757219089894,12550178777523174705137326946146666846220762366917065976859775576261647656324349506107995909725671,2228552017807249618943146270184,421299187329251377620000956358549071181532897397260233974077627881,301053965632928879660015084,2535592584787088897419703754221,9220546852599622759398538420189704391836503472924705725937,28272249347095506948278411880870470918292758906256065536310385604709228018,31436512846421143690739,28272909931617471003668526520051107260264129299859912251962916399222267381,35126762546024131370486,31731696813386354171383,37340155633507915406840,305885979562621032960138745,27747164064665387048442,309522645737428272843038203,33208012896797813874172,28272734687024206109202192703652607415546474163039078145696219001741811197,287751354254497071139167742,499298908349729660140625407]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 146988120382953945184302618644850831276253851915680459359362666876780890089965949996728066184341964400556238682914641530107693729567887313307652335816947244060743354455489945555514133474328308721562090752950001088845169579436456134381264041842004520698685638189371810750985385277458196546537243080350367534981397888030633577650251675735528577509693088831600336144533122913642189396033293531927693684964440289509021601632076780798407524503631494488198575681686858102116556354515205540709693044331500232853679917556087040780842360197602479028725400001277100382175373801365883106920006478441213486114762183626266035691854699564264146758998361386007059490680377150147495579815158257180347526014062155836812619017546257194625092864127135477739520854243114991811206336320092455534881376915405688685944531825523730132623893238531822207386129538427348399305300796460305715220899223010975407492612060541973863613452729987832507902097271450709079777417581073957950599854856196420152591833749203829296430162758862634748553533929106281989519714338000554124901108162091260547995085750073704487796011018308214582421447871880245995495032448713099254163278536164813618364044058298663294512685952523743133796884806604624158224999210279464093736970570098981481141836619295725124953723038872767808174906982854992753876715226451329936661364850625095626877775883517819832773951740040730198789112799880804913057082950244153659366985174463662396995659308873635144112439026128129949855572927837821905645028422633991172142342395262643880155337638260832517257352070287488621495035517165321629072332937221343638455656845453316961006798511807019637738812427680370195244902959200020693388945934485701396501677899281247515090799302118733659422418664400757954381608213803479544608937158860099040324971974065643483537803099094101756781028699523080572829396730741733558372338357148380057310750800544399350737173115877580604086251741798436762096520696475971748120110758910181196754712968232761623562995249999146719463796599909300528118090528780138832675349601548131829287851400228338116482309115109161417356487738850529787926828257644009122683663816567957321625961666215847913557826518453860501551639868114077983804035799365388511945033153680590640304462319755225560320830605319309065326292471358095979506124225563991265965969252786997165541561122699765056643969724792087945637019946058669791330756758206579859651097843406974267438549360359127690197082294685253408031607051397916942234933668827448211324089784723176364408163047753494222569803379347934770778109898981673932543435718314900853689372819781398101536941898093559782860720948955138046703803469522664526958886340306265001281076137218249380811584257743654884015500290869611338497378615278160844945350917267252431833556930225645936983424380183261444438652295237124583023262252009528283604123569906769536785676132941368221150684611295627777299962677687471510802050163530270085684395458510426859064066913708162446498082540822304628867512166287065815334128098695624676852279114643964248039406122602835666423896161906467087330870100400557232934005250556867984893098103758882339714345715071684759239005688389546837079172822384308197297484873871520035349618014711093680171852922775067853450919687886798805063290483998343953206030714244509750175649064460243247878264291253893549270259906943128700092917590005899612554977232422693171362394751135884352269076338930910933806824806609420710743492584938853141626485597529720160810311777355710606290420455989109072861367001363450146644956931963151425621829862265594073523194326961)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [305890112173789270858407424,28272909951363928235272526737682345784872390221580677305074300945530527233,301049538270257989645082114,2535609513881066546688106077699,3783298311493408974358457589253,221258367852090647583956486,454574852247034997724978695,259946060457416992473521672,28272680742444085137652630865262765247841307056609126324862674541481467401,2535607094258377719380438392330,28272141500726418308351585713377924696804370869534498511931403540368203276,1897345677498276862492949194624405123751081299387283648483089321796631563295170061,7302192384999163925776390898785807,3783299521305104720459468742160,26043881727983312981501561618963985,8276074915343750101992632363326994,3451282952242904590874297196119133151682420320610554542379210114506259,15542774161088553840314512694797576815333101527355185108882009377092658865977869016596,15542774161088553840314512694822102735047810105054026836172059990787318397633965530645,257528946796050270118878742,165508440006055502898292060618570374679,1897345675179263130024652611406535045174067729615768497864444763097618275378830872,680645826567266807663659115866879775743514,1532004245303121912248208855730794292751557906117805905378390573274126911172351884776739905051,104453772075282772094726903723734515975730618862904663531895897865135824961911211257700258590871199260,84415795527863189866518670230502383162,3451282952444581016025600467593222841694666975364174051740612551941691,3451243452299705916166707883591686575107133047654039741771374675795517,92085665628234059077407768286668297632369745895001,84415795448635027352254332636958629466,84415795379310385152273037242607672924,10304662511008142373501665557880414,1897349296553367002630125984446887977346168242326041998322314419534143369214598752,1307904423212667704817401988446816561046234199597492159025480338338992487691886595975093100131,81853548186593037870064481060550849173017295068772,309522645665370678268042860,3763488853160777663870545043053,1897362868810449794202046132691617966129469962650569221485032677162366787489537648,221259253493999756571614833,1897355626061931961885196824538059229291148870005075701350416903983743955413409395,270825949229279794121285236,232140323001611660530687605,15542774161088553840314512694797537896274313423980915633399743034489019976188738870904,4468072241212071550,10385831787681784655843894825721474,299849024472097779044851331,33060024428309432409733,290170533230544937035505287,2456294296310046483452294602376,15543233672049110662617605114038486808918852688268930631529980411491334359036741459593,28272909911868001572470003659855950400129698269536722182998169604263943818,290170533644843099149213324,3179097725453571856390997417613,304684728327155587585941134,309522350535431527503634063,309522350427358332196888209,249905248999749882155722799963804704402,137394891865125884497274734685390753587377608629907,276871759891869938404859540,3109852884902137712962876284565,127329866617856274647532695396135680334049287801055354544387931162398336662885362088451738,299849024472097779581722267,305891440447455566609850012,14006403421800830625336938221727938027312783008,1709738132888103996975061508903716215234212,295011107998866309462498981,3451281297096620918412290513800554508806884387672849985836711817944742,3451263201769431365806766627123476087266663271817392426276367875088039,232140323812314550784958132,9991888214348535529129167348020346025672089290,28272748106108849235114613220471163910895542953659384115686609580534963957,15543196610438371051046504806898928292841014134114690787630955357997424056174393073398,276871759909884330202275575,154206675261193696308501428277889605368,2535573241235889101223127457529,295005647204103772118818556,295005056854223827994550014,158853131347912729524206188827331960575,3525804362518949643507661446912,24339961177120203964150449554628353,2456305175609279303395256868614,276871759891869934643093258,299841940598164860685459220,1897311298961005107460267662939152575763890684912694240496940590990485690947608363,7009648574642826795737929070264262710413197231232943173003245935928826308340782059437692851114801288303484723,7009648574642826795737932469964468689866691183410167204275455145364174417581961468684133323161315030329335607,227305210955793596410339128,1372167394649112762597458120581828032470896,124962361269813437712507572271389974392,222469359995307095705198457,231610352485243692934058947423617857261971323473364626937632973639493268807634,670544266744570166231568545764309686233581110657064915,7009648574642826795737929070264262710413197231232943173003245935929022312978132782856416754042607422845951957,127326405927637433060004787454531832389293675910291713638753143014135018175824011134443488,1897362868036793623783283850755603946389185740636620450576188514677824008448385008,2297839181240535336194228264945,4697649649309085237149042951111283284861884755163728658300568725123882545064102896012777612545468547021938685,309521759861239623446208511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 991726779686230905752665069220534157259940826399662400163801876095780156567931675549588400567509964563298375527941852617194019529510511727564753380904969625858906269011513056179772240856677163152673948325323997725546845275770339619926935701396498021982742831121808353398500809988937232150469650118201854740298750231416599043714704240312482788284062240423631227135052342110222398942063778207929632125518524532612006212554744932068183319956177673707812174989485862232435708204835440925812912388412187625031192381987196025040679408123474841049547036708178507944441875888942445642971299485852618204203571125035179578864467510319533562444561531003567377333975732193228435286021469602880174986102604038805628343120248153437760186231013176850777037707895032944622796975473545765901077281703954699942901484562001940197478299000399695878654814362107325041949169880100171035207570663883938942596539712518904103984172948041558235551305809823807652499920261745851008025347938046871116787198471788946294827066608164653475552418940281723783961762910990138241887991331128580502895496459283494497857655767404473369862565666706268005436543805205123966218525300156835456558987675705349428564211500337116343696883682645903760108469133896226294100073162483289615158983338070484107905955153832735584068675691937795120817863011472406469603584488201048065603739171298300191256568857712244565466482435854497955289226061318535909395909102642176124396848554368411988549745118285652187201361275994791850536351349926327383463696104158748807138483605887686639553068230259266153273211052037394755018424257512955134094954466572988202344684906876627457908386334752111408584685541011084090994384331444631824734323890026531452557891506138970116950475004701897654003092010729153696803215539811139831253732884786062869013361655706492904310584751770406901279196123509269901180863692269281448668414306058257370393552061255860036254895509035503641613022760932724046769033473468991054625255505993534461819968574073896453573462579398564743239744806888987254631506407302939487362620035043415451121259085397429284004178879750225588511558824467871194778583316580308748630630610596846104312779039098786405056236786080276679475777714638767885206923608114959862386493192300265442294903486413246609626066090138923362292395875088096876454618189528237405684700047496545375772442821963764172307623614394182578779444717497698719237986093736836742481792129552077152015701364043461173664329509112537920085794980558881406080696732286597362764359936900043022141527590146314364374969376164917135281937076116784610449212406961056792530649873310827193027668671862454122788688533438585178328651832268715147481080689743557153217601141261781735047684318893830998447406205599511713390615047504904677883348167353014384636212389049203819280962734982713791815011706992800972206871195108732549002917672478729399787295024482188866251399896565441844415672497349771820677381246991667689138897720644272857608598985584915166615649410479271573859415834410406260509245509856988800557558419157662514852212095410911877227869282349214516940748102387729379869395727730124065172882096683969490539726165987250957920139680956729821625391031259661366280666193611567406258826661489162)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309521760131525973862293541,30911659965154702896475840699179046,2416686261748444148607893676072,298640689669089370341253163,2297893584083135722607916261421,231605383173950818782040710094473805558014244218614717497632727143144010194995,163514354633383330987262670050824364085,15254194490944023158251888755449948,1897355628491373635902142428354887959827748844244375501987106774621135146262634610,299847253584602912997941364,232135009168210984311365749,2139382855178826843498389610615,28272909938191856179157418461988051156656678265698025700724730134669729927,299841940597955952402440392,3451202312877869500522267075301571157018159037709140877722315709128906,299849024472060377393963212,1822441189131085194763027259608,231611567192600728073285532947494398580141946004321334166237718192814537744614,257528946796050267701944557,1897311298961005107460267662939152575228759923067958459979348364736614755154927855,270827721035500162018746613,301050276284162519481884918,199392962369020299233556525528272511240,301050276302181319259103541,299849024472148353088266552,257528356446190116398080313,301049538378357579942175162,2416730996874286876269943759324,3451189148037892859902545227794344147200156521494921179480842002768359,2416739461273719729719708131816,19797533476369583633679354907599340,304677643984709786426712559,2297839181092961383599183143410,18824027328157957710540156440846836,3451282952242904590874297196119133151682162810941117155402113076339194,231605383173950818781770969925366568636496825118491948615435734638036477551099,2080014525801965701908995551081076813111805,12133042793893494673844923473066356216504132094,1897366486540148516266515823867293040388419940066567825374726832346384530822046207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 177429123485789457849856576057803071000872580810365115672057301783764202450304294417915832974896845821743442858195015151598922624810531361520950059065066264432602012787156390742300166136355948217291793034215083259199277474261107960848370732164427433759096481645164007669134958392176702793676921119649308549382223980209799451798435369209457707578355328118130276458763355579985439944169501201997222792723169254715326699120665069786424006852673205877121531642387195066920813474571129359632268285699454741467302469709640950787455795539653796538840535332494161102324171718967223765832734595087720358828291791899161372753598612055853480694780241931789535453620062236831629255670926014960963259470153144695378562858902598171837800404801971924006610036131851663189149152398534060659036299826750783749893146971202587548462368045346974049412276264211996516160190379454858225656853015786281099553782524601038642803841745256484558230088606142577237772822867287639033472211137422560300225463785467392166904148162086777253386569708331133879156122102522084253701206347463331191466814577246440841887604771470677309262747653325049507766067094170204375809117123370468230892393113410091360525773606823033971945504120096369997844333387936982193513296549996814525305136111603217721684742701603797151895929837399141000151425196448165039531994663564557334352317007007068160946154240966003680605750721842063611891470221558052945147813515631175625753455487567211701919016709391715736718290616075474552619500135933847096365351873442242072747120692133952821294748035247711889400116666829623138060655028202732380733517972059573976882630926114334543093438730835384904578231964015154733297971957498197323045279574074680425222868881100648888175522321254827018829346257000104920937724843931666660854862427639118018793089604943990410895587581555899485987133848408037010998112245453114038004381774248107338043752302155323206933337866639997729182572304684910891079954341942078533833991468544743203495344852323787191253265033884386679832518666785860578564598868072423656861117201132671255575757313071245450537688335088362209837974399784194316809531945889891565250300166240301601235685047154108551910685927110590150277753329679639476637048294932705282787160634945416289392303278139107904053737729242590974986523921230178291285753277281136867367003273102539365156378025695052916737618988174633971388579400051861103192192423551978268704783954949478412380031089506199356099421989283452240921046597736355141477468394630685419931937751608232767101175944052701165139199545960219627333252789843348038330289874802077740782848069764882463799244239901988238190948162274576475152153636258118892877440922578280939611609606556743284212666910062690585163991093274059730322599674038676861774366166285190825078742479552925345555056394091819653190533413445314188595097103420341333610475944783098303734394772343109781395018780628290725163683495360239036307937453439413465696351421326233239494214505696097930377561563014338672006841693440090190955544698814409432268789)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309522350517465499452088870,691530869837734347137122494307788978266689,328834907061401578908131963,231609579934498554818937676002426544115905144911795048575875536000421381710473,28272141500726418308321651602217598710509704038659589645413699955714433674,421287737797594343249822415502239275652462895955971791514720543438,37217667491042757834708106154536149257462583542060765620107074734491345615,2139382855178916906694038692560,252573441607618231214372233678394139346,291384920277302867188097749,5665048141533775197500625949944330045382632152,5709671416650001182430174320750046927195120345,261154690966963866065609434,127326405927637433059856491292816955184282300798551005074252586463237011477509787918541532,28272963879486592319219474682344627600877404257433735077995187623517659869,309522350535479910310224606,1897366487754950246279026536264739743941674551189907084589407347443967885554655969,3724005336778148101696511550178,2535607093520453959427827049187,270827720116710869164892900,4558181610442859238,290168910637725959495099112,25475964284228668315058909844972265,19797929608717460338546900405560045,2387025266911773189790659453678,304684726615631593969066735,231612119992907800814860822138671778761367313624091845958225941789970982675185,842214021490774565354243094015513757326143006576156635317609457580728345034820977167068098363568882393843,309522350373271147880817397,3179184781838330948760569815798,280497946928776286155481847,276877220794718876200477432,31731822944967077962490,379619974628471217819820795,85080734143383199721626390246577939197,2047347418577496177410013833326671870894847,1350402616338675437877422097699664854393603,232137076788919857973076741,19554303001731214255016497054393094,1307904423212667704817401988446816762060636247773569205410059036261376666816344478210689540876,256320610803686895212602126,299844891680778949317239567,3179143669062061910571241382674,270825063190952745406735123,299846662568260596524950293,188998372609880012572885568808486741340908385559319013544746545917523943508984777464521498,1897311298961005107460267662939157326090493728263356375928582907561593165619569436,28272869506507213068104554817611560395800364088413155255212049556259119901,12489680591534613516787882594708682994537505572,1822468994867730253194719404837,2535592584787088871020418605862,3723878399419406447471489753895,301050276248127125394170664,3109856503562993133414639051562,253901431413351854534927148,83086648750900355681845256570205643567,309518217960358054099690289,2535607091896960308352077570866,2505867516734332337680407634739,2535607091896852204368834634548,127326405927637433059856487995982665605511660380602587841921515448157670616099029506007861,37783417923224175551287,691536856232048340511687632346929394361144,10973262587139491819096032550400008889999762233,3060294170850177880286506001210,18824057038719933631408865756586811,84415795260468141380876524249315844926,766335836433808616182557345210467535183934344572707651,1897355626061904998647118800218870208074790072412241812460546126792314981249884996,250569781867939844448132107292313101137,231610794197009887530141334270719681739564641677597304886714510855800586937171,1043057917359205851626344349663089996640378472659419435826328907163329035864062806935327679331,137757279540889691803220888449577798779914090849132,257527913670269359289574253,11330118039871142568258698216624791912475992942,92816461081100220736602829895634927973297193427823,1897311298961005107460267712068810025727240361469642978356371920755258002802746233,33832327020622881016240913838121850,85080734143383199721572292067951682427,15542774161088553840314512694797576815332700032260549918588358460520936799997412975485,14318407026049481629844376046253218470037201791,3109858921414632362672988464002,231611678321574938978628371638753226050292999529506617773390001946589163594628,18256159463666447011697726579057541,2228535090779595582482363753350,33502710378242754945927,1897366488086139683138061390612941172692066030104514221082117099618294029503341449,85075865770822368599579218600347804562,3451189148037892859902545361598827966617911409563570565697029275886483,276871021986040802896421782,252563705050749298268038062467525550999,46773449806549502104435078530350984275945426690968,15543122497164793144632435178210082857384058841391570942713716105033130153893707555740,1897311298961005107460267662942151212774439905222315428757218232206388473021539245,231609027349945109145811724028974217569166758807493161108682405184619925447655,10304662544862787743228544013280233,231605383173950818781770960945899661321873213540184403956513020384634464347120,221258367852090620199019505,301161284455065393989999064354524829058978784199726155519865627642,20321208358193876921044797764773039429034776696203329219842655043211994111]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 180679246131496250501663297085691515454648074579621597174895510416149729375537532822438850125071060124296100140256646909452849422077199416749262569056624736756387458612906198230320016468443370464705371682082745921621459558073417954725078433890316563328577848010442902979506852128425692273842339020682021234214413280464799187233202242543020312245261629680642793431253856403364485560737029128480288193126577546957503569494891706536012668214171237315757715090615347504004676648003798982380235885158006550851801398322531712301455167209463138720715591332130305952174632163985816551001427478888897682164182004386564172175130803427248710746951087282036970721779698215414903821957544774513218876584244368187188413546876506823399696483497917765699105603077685904478306279247091215052220020696629057053496585464344863426512392925620723862009263700220560385103023857680498036985926289532115240969453923336226757758130014565537914256535132931834194912187078851292655630071323360037829498596775847915010883769422108702799723731518898960980429001996582908665013540342423581044992462992952364645861451243173302503914009244362330664490532744031835719697043161475323123792814955294570096431421762704704795126122437156430327428771594185171117525621827322926647596621230074197708610789878416944660478809670913176916183971053976634318665305634301165895452955024079440915300281655260014935097821962252470899246056656110563734312800916186239521364492444378524158577425185268161676273415097080952632804524803803770425039110899700007455999215497634092234247448412013413617314632885818966463090562950475307575988482277478153518270913703915676657337390204813691559182025852294847506432887912439131600880566164809684446547470284526970354656549897520064351160662139024701341706846992288268845858909401362639705679712751117266146776781838560195058282345599364334228426960021122851244405015148539561500513753692639247490700937919128721130920463315481592259162491092403724186320627653157118973800162694886246075858355338554556382303692008171143866670680396819057581815395327219846611209762619621392507824718982935524453419715113180657361840618917078092206757510042597792011900420261937446754862736411315613261675315787974336026776031352292764262895273490935636372348335867111682730097379106677931014568414001571816663327835917264300314047883851978773136179622126875857071250690302570357876944238906587568133149731413163621273182116197555002654160882348499383437239855584131512350702033893544546639788488214401789026232082386021670456958213978645090079978308905395074604697378445432311048744615228965307360657710137668360952706309637703682650012530703391394461969673119094811346911754912976184882563249594138466890044297381601677744321492760995633193138556469207757550843063952040916340648525563859118039949316541629058625209553522848225093073518333312899887512722857920033091933798854247216752525335126645598193844127394065339783112146719265834843123124486560734195690116050379402149177358822324689072365797461795403238847706851658595203385561498003490433676248447768836001202977773118063228696488089671548321860822559299678367587253250235200785376565751470318167409510396745005387759429602579690979454992378134778617662)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [231610794641855589958164261521187205260751377091768245196825420307548140381258,257528208872237526721668341,421287737797594343249822404593264627467827839394337046670279419126,10304424826520156300107787429717244,2773102963397070214430432929123,3451289524619407524442501288635558318071192067180816332993253404288420,28272141500726418332883486988645253744047650731976748277575318338739086845,231605383173950818781770954948627023381455472769456547704119183472292784219647]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 468983969540381016367826395765698527351201314629018628774197892654178146909390543452362527188161903918075737970150459585080797574884885874975596994673181594258039643761913884654210273514447442299938949200071414117298827800732713993179860892579443360619345229898846785265321876717068156152352122014790156891499389413245823646029208012158186281371260782244675580631678836737759750387985282742377553725294069805952030135839995211891649908492129731454623478264390949602038459603273850487422259276370304943433499832891762158400097636870851414067881994148981717945458028868527505705828355686554904154804085569450899738325985162385331204896116116730600740041737821233685217691409404389569118858003929698262830386901503720600926715553174447492673982012612216095412683243968785269837566237115943044102387670851541673419750238713860931342612684178363739100125304472728531247897217413708107606991282189453438578589749135714496601339908717894100401908866905599641368053743292605537004782425373181459031624583291213258983022818613524071490040134998338675483606906057741086630259236725447232908286745385405457349234751156406840595044645751718676046448561524437054085292737174059248681864761459011905110866225204721340054927896442447410610974884180196426966045404689640861158516228233044364234614856936150149814850693441464057750544999085151930419642717734206987754089123899656884921351790252849181531258453264857649956136953261992596810347668456540126599503036226583569812101406307202772511616533242292260089015192515243044338235694669152432038481745132850210186461470862822412484429911266462456729572736313497084079362261185325448846665040776946093759630398578454804300044055532866710586061282906284304848605697451341516088505541774224711289877984339243148444375947983764598164287992384847324609848727792565475826592035020588336531420641360487333033752683119855424599141606462740806342268745644934864428428252751555122740692848090612810068407083683209307476271707037980026241106831220343912159313671639566210542138310789990141142122287002480441440692158764747760035750137174408867739723783377725203683975780913672958075129969265304080210372682175581034929827572532754534553579651752082041010093319872255462189488555357180032757495640396196382196364162760538105155154623985402114730697011810376484435439245896478568560224271781572860567713069867968038642691766668291652146356424224373669434181602190108782682768029816351556504330062327258714431416193104170526552879764714386474317263311219710762663091162351009944680822417976225104288719724100125280361945249043217877330128502458725596401068465478791459884389767532951634930474535575357225604860258040591494836150827180338681009410418989392270731793835456689472919050473993276052003179584887001108727080260122204320268073086568878275665432177845210416)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [25962752060549764298616001279075844,305894244748919932557600425,3109852876785534289533021267738,304684285785520988619187997,275661653156333624854226718,34535655960183509002015,30107680711777067640608,43401632217767102988249647407136364062855207179906605685285233559890700070,42959920451572506905853823031950634433898336205687700945754832009567545127,44285055750156295153041296157507823320768949128344415164346036660537009960,45168479282545487317832944907879282578682691076782224643406839761183319849,43843343983961699070645471782322093691812078154125510424815635110213855018,37192905966481294403371,35273525729731376752429,282916093842033504995944239,15542774161088553840314512694797537896273287578812082382410244407900586224740366722864,203426817780340046838470425966030798188075538483927995783294330540421438416821752053704497,359164673916614238786727704840782591523324544238596191072234217624435738453810,15542774161088553840314512694797537896274313423980915633399743035374535755919516149556,34978377824552023926581,10973262587139491819096032550291913697477961528,15542774161088553840314512694797537894081035122815727356018084985960823415048279041849,304684285785520993182590778,51426725805370403228738086498201159298616447456403978515130255,275668146175924032565716881,231612120127679560573433811726488768035393697086223647407682651060654795302802,231609579772738874816033837234424453582895666185613908646646819380738229970835,2466273990020272877568820815764,696969406425897053925368457537443566364566,295009336624980509334480793,231612230461269522405583248652391315920489995601200220974039694169683906701214,231605383173950818781770954948627023425038203540705319114038531094315422459809,1897311298961005107460267662939152575764021361317203303929697169368304569133705122,43291204276218453967650691313339931655619234879395710483802089068323678115,43843343983961699070645471782322093691815323597169341408215091006227621796,42959920451572506905853823031950634433901581648731531929154287905581311909,44285055750156295153041296157507823320772194571388246147745492556550776743,45058051340996838297233988814082850171447043334443904829061105739107674024,43732916042413050050046515688525661284576430411787190610469901088138209193,44285055750156295153041296157507823320772519129560821534882903026042152874,42959920451572506905853823031950634433901906206904107316291698375072688043,43401632217767102988249647407136364062858777181123012055822099925395842988,43732916042413050050046515688525661284576673909658082849103057454722459565,8544730459006614336523012912426528592758954399840983209960827647052983087324660581260380147885999,2379064286674597869600624086973433372005544188856580193578897869544906421359847345,878082751333236617836270660462061556874459347027982722771875571455007370581626952766441980926900954867635,1897311298961005107460267662939152575942449103635387220693476317331981214907770804,159656301661702600685718016167824287237089135693053233428314699038199110068374585069053878,1897311298961005107460267662939152575942514447156379281166866529245158816368306103,5338490727833624273687318809634480138169881717256897692251937096083384,23071090406479493722276070411192226173704671631217929390631065870619077223630436968380,1897311298961005107460267662942151212774390873324377503949462232950781070187210686,12549966893952705939922378868095781763287431352637603419532289853703157764344792702348380891916224,1897311298961005107460267662939152575764021361317203303929698497623963068546492353,15542774161088553840314512694797576815333101527355183810787986491765240626078208829378,104453772075282772094726903723734515975730618862904663531895897865134770246898842428721837502073087939,1897311298961005107460267662939152576165456562267969364817090120928182466658969541,127326405927637433059856487995781749271209864373632124135002768743176246344040581908670407,369115556585446099330940836364966708653498828733559155087485371299406072260552,187012236975478749053736432584325475189399158461646228683885409567883792361507716235831242,1897311298961005107460267662939152576165543685188536387727209794875097172592043979,102809328795260567059844127687440644204851441232440995522169123239835002996575208625279041811231549389,15542774161088553840314513097267694724643835546698120736474349542342307416380749916110,231605383173950818781770954948627023343353152432551116974710893810979071731663,15542774161088553840314512694822102735047810034273300512353998240290939083364118800337,127326405927637433059856487995982665605514950275737255873569847363459386959276276116858835,159656301661702600685718016167824311774980010714547022143484503176991377329729340833933269,1897311298961005107460267662939157326090417475766580028658483485056358823484172247,28272963864676248741633647853491504822675701879797151895028127814173239257,28272963881131896916597339619628256438151429132913441639365318245732493276,1897311298961005107460267662942151212595984911736132518817176929635578132776658938,252573766324363188656331305122440587259,287758586387105632583100412,15542774161088553840314512694797576815333235315486839856340757338404828236544785655805,304684727750556296280549375]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 326636004318652627105743290491243127526554879302733442519463329969730130655808653078515823634539081567048105322737011273276814263726650074543192307955608266219615609616311830417864972261520038884571719816582330240459178367158651526822729289255269413338141524027593798518256808420661199938035023902008189442438197395303149626570163512570152118496365765792291358215371867231206812099215768204325513849456259425563964549302122200395769979071056964718482452431943343027577967350928649152043615396402090035227602785583002535944271652798475195860122044207543728904591981085994495658505568029287266868879529079896278561696020018592332458451223142941960368188431953627766895438817007865570332631142438529357157991638335078201455352249519508854486599178464661058856609532512868793346163812493054672904900150992681290867574178986978224514734768600715113603139282389908560815200820262071862842364717395407893526283552676424649158057134184330835615374427172145154465175488941974830070892552423202868203515215798739930449325967397248960248467418775195602010114569430871818659976639940989974155375814345969179500236923286935164200844046261955215605968767079725656698307188759013030200767034493256991973886327562694939616156122124419262438247717702040995632792337813753928631424745125682917420428644065283170677027899012606973935511005835772462141909725971125806447069727361738716661666716015506170117891994665316720427438147196985416835435056422526657624710527332467882714837088948991076439739404900481147086763685486546306340306355668512753854302648067813440814960780340026017267309264113812990164343869589095357381074647234425886814071339423736615858372877539413707745443786401011929402643103547552428062570819405522389090695212536228517076826126553944451837429503772740702484836004460459087584401355375136720506413060245309689980760237984540523928966366327816360079904777662109423697121565502575728552598097564011691395737662063287726570996303982051748752952010930410499472742725263497452659791326396259972089297170526507200291813005742589843360205362733940916855880335129406573949449811526734795720308413694561606643882180022093084839976899147511827842216475049630113272982662380476758776725331134172514589497482002024760554760622275838705796808362800603106820274191364786295271728190180063569546150203127689897644752614846501112188291643450826730312989911386230929623287081532637987308040085000631101827057085755165930486572518995203407106559209646217533410288375234741882631322044988674601453417209277664684176666994462635837234790206095450883096159901242281698533750812690854621619211609738188715128960274258501427774594060454706582573772858088037711661574648419763250523216632584655964141368616697578235315208538986520037868692839818287360878197688188668282727519686997460486656567098081745765864686358593254931135863973246089282683061214037030743339472668003902998582651906805968040918850572422272575012322263006684983990353564942647755942697269743203047991215050054176180545012966518670648772186935817414869912513185170278679717602944155351338816586434992901646511088570703962958838442033141055250973220551835669547741396824115054826831495809647157499278069382698650232384432216061743312002684840598058017235727041036561)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25475320552990240487950333286197248,2535607094258431808755455010818,15542774161088553840314512694797537900659309099387256563939679247680246071098826565638,15542774161088553840314512694797537902120810758498889421114609655055443749305257437191,83086567492464192736482694372107757576,127328348774391736163996992906425717982417283138884545624520757167310970168490600292427795,15543018735692702419193171281690711208175534819292014527739110296654822939172080461873,127326405927637433059856487995982665593539039770414658283099362393830852490720698189129800,1897311298961005107460267662939152576165543687182378381404583604230807763012560969,1709784652054546490447455898440735478753359,3109834742898240070094595467371,696978712887878944851374579554847651440840,3451222058932557354994772934899073467674192015386982979673519442634956,170160738040838450701179124436231825614,2466273989577551046188070643919,36601799290461666322641,3050356800613450082207563688147,301049538270257990450391252,2535607094258269659375781161176,3367340786148932443003937237209,2535607091896834189970325154010,309522350427393520863946978,1897311298961005107460267662939152575719441657632174897587394429955626966838749412,11882813199100375711498403843492740010408710095608899064633476054073157233719271756639156071704813,1897311298961005107460267662939152575942372871080438690785974183994372557124020463,2535592586705766480248910162160,2436557382677474330521583986929,297422908529495077502527731,3451282952443771846406670980594552166589454662997678397950810368944388,2139382857244862179753859852549,1043057917359205851626344349663089996321589464952563200845225935844906391311332409408157133064,3783299521305050683868794792201,297431321127621364546644235,24339961177118580614623372737947916,309521760167592153471822094,2270531449428563111452561447548084498639123,37192095100820371056917,28272963871259070415342849362619478227072989512075579574394188406617188632,3451251682433963015520360987681280875231158990523183980443587994626329,3451251682433963015520360987681280875231020341238784017852799292713242,3451251682433963015520360987681280875718035856213966901040313955428635,3451251682433963015520360987681280875231059955320041150021596064688412,3451251682433963015520360987681280875231119376441926848274791222651165,3451251682433963015520360987681280875231198604604441112612384766601502,28272896448349914633789101704814029455592278762343867585238072006152726815,28272653782499025023142797211085052929894060098557996201202351796919216416,34683500108955326228769,34093276356190658504995,30256281531265033840932,34093528557769791252773,32322316867520503621926,290170533230544935961766183,3451269786399547970768140800299240713989924125364628128755853628451112,33797732176031713470761,37783489987423336540458,31436548934596890372395,276876482852898336198142252,301058836402119036642306349,280504588657459513487665454,309522350535453520957974831,15578752659892632836814064888850737,10304662507381364914657772127955250,28272963882773383515746824115729643244877032755443372248092748556904343859,3486192698523052831414101715252,2535602256783509215467315276085,28272963877841690363664865761542986654102734507762211454872290824595876150,25962742157029450015573801280776503,231605383173950818781770960945899661343657270362545132482183098759773244631352,28272909951364128293289596147264114695374141668918864937745175892523919673,231605383173950818781770954948627603331532294568871126762372756802449850706234,164842852383184686497463024529152026939,127326405927637433059856487995781749301145802723258757663475941955270521788544995694684477,308311653486127635640920384,301058836456188620181383489,15543115094615584546101197025014308228568056621676715598670374482454919723247811864898,1897355630368648642229175753996260447664671098545755467844919949560971275779090760,30830530399280810930386994649016649,231609690268080290132931032678914866538073195110693441031681791225152643967312,231608254664400237694937286557694990286249639269571512957467458698458678339922,1043078806756431619623681411188441982307903236513117169331569911187045750951626106623376140632,3090490882948668574283044218872808784449413002044234645979929584956837306844359002,1897345677608880050277354707217772777265814249843480834607477318517569360693209437,1556484487813718905097039064703740935331278454852785813293524311930034466347798968514177345915,28272721146162182084474818553589881375085179546961333735442089258314541494,26043228021892487421968038851881406,231608916922003560496791125073976636731090643996099557058944263811876898744767,25962128096456822802569694965967296,7725222366717267859826276968406744652862977566319730093508350944185580017667608688030542740747899654703196671]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 153802976861362509247449224983683685498770334376499132014236658511940769996559054492959995140575305390869419502453156036644448218709566926798457935113064925066852097218941339067165337894787822256966399041935729682760876071116627844595135934133208764853534456906686299017957960436189413926848460595166284036577533430142449804953938541971142607888064553202282764897641440355783912999461769509071922154157253673527128691996417986645552174565323495370142358871560373632006773083070441322018382956497860222515930171303737320907667304233417242013538674301717735912465056128757878626152375938037162098074736858312324688067970038909388216042103570924963031784377371086840733352005988866506060189984385005968343635160893111050658242620385059684902499687476131706988523216907303953166091926172612156410275021627623288877222436192488819532674251887162861084292719168220931168598221352727219236440171835158620418463909463090192211162839502952631955507206615643123768867991589606316563344962403613099211648515046758652511167336407088371818267664977292157370594932636850478563993999668614215094071995626239824525010725986827358208102558909264832367789349760910918254153247557416070734285095336297013456212510549699300916764514115044358860258066651268432064651578079066949130298004429024934305234872642041627407738919141284095026401156155577835758363042189893803107817742765847486228711380530815647692384442164360789909683066794667022857955815174708710700229960310636333630144471201636046806268042532369749639187393066176887188053320759951289301668283846680861100801330812046103593972218792874989193971346682517733282559401459659271208831053973662671510271470612861012520243130391315294847778699020388495179668546088046447511624781209504107875106939909966681390736885099589955610068542872804299128268361622274789904189124603671271290553089661565628113733034802264707075735492653694099923124048112193710380150323016341896363992069939294539569458050529535640804211427149916694489572318215741980132621399751208081247230586480089739843198301653338618263151712183011022963427434488022651171831283296891990219017997377221234464963522218375711709704581424724417482335615424361691735588943157956632214726269466065415665110073215570949349855843017556233956567937261864346715246305343821340800620702360618981371223304704745506721132386363542674930076417311699322600676023487699422274550724869869773321663813383150896603436645684938126826437790739320110488853131691736184564625150416969616381378915441267144945587861215247072855858404389839527172877374045275902882575682560719406704537692564749194755342063366733303975996853121303082089507330576946590286300612873006032954960007645120728950664913507724695470712052047408071509796839402867031004604283758223175338824995034710547848454071966762418903166308504784392423194717662881472266434908264935527539431455453478924297134128783008185484531044481772516645914767616874287211596426128462294887362966555334248629840276224286632797284065540170378574789939797788538735533343427613257137486205163049846718561410300608367766254076642076157311506811433323592829336840262795894014747589948768300739182938592983617508773461974025984124608041617037525013390)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15542774161088553840314512694797576818621747836612359076471172883132549913427554806306,28272141500726418308321651602306861582329632612180217945339008453224704681,13381971624003563297959823989270695592199367342,28272141500726418308321649774002322190121185685922809798985208604899912391,3451269786800914682903080555858721245131096264946325789788383712029451,231610794493575883288835742653076740801981140367671658017747794140006219950860,28272141500726418308321651602217598702533930267144770074190090226468399927,84412874365698203239933510157681470301,231611677620542276722306098976321458278391828737343389765695179894543569136508,17039479116329532073174800879940835089228737405,28272909865788852138953381222695490512499002531413988008507712387323014034,15254214270175963456093280316828565,691534195017143929435960585835939360058262,28272141500726418308321651602217598702534092675034850587945770227017722777,15542774161088553840314512694822102733586308396942397594150313407722266056092145396657,231612119332308471318388494800696644008020785608317608670434710293894869035997,289508495234791214977235784173321987231877495594368554868718150099014176222186,62683794726954475023885366695225596425801329219714257278559193383389653630706800899857489865436123895896133250047]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 64288906934302426440799530573035391056450503160796647388256944282671706635191082230338059086022744094251937779040873457149889857452552159202022995425170364269498971944772454798316945489036321898442430001783587162318228686874688914981503164288410622388496309316525902335573267684590216850694724670456043531023496349423667609217741542272499000416880634558222712194179976318772010916525163317523445617414751926633335032912108328835506242025774195495177552133803750128348073414854280647040688268429592460634878438626592561032783345165576851108819107265396350624480159248897541170431309908498141046915709604770501862997627187927854553173214814040978427760662415083950763280466708408208684784043861943413691623732442982749283950675837026857465029137878654974963708620010832500493803051684997234772866335004415007850798058287556408200569937389360352884630728358937539224127791858855360410435784411766144469092345813831785435536392139276096027141259438245961833234203667895320281326209434478933573940231688474360088062906565818774467975314366729881449764271487064791228240932855490184428326913775065305235618055189106760146399608789404208772078168427242680647883486866872995925001294232449054677579321778629232731687124508851515587725488028032808161058135105034961448387081756781506471234173365217380807489470326213168065144991789904585631646776014051436103666234916661504885146635692132403465117522454013443115434674668655451885540683980606459818307440711508825314729455156260605724809513467867979886767612209171361371637823187161119357246114846375020154881432293053852573464121436887782475085850571836701927727266973732789094246316415057386646264040739522872458324141084565909734413372110898722177977613919199154920078044665218426523024940437168273316909221265300956535013794806726566562405792098312249007922255234149923434426105373481929562719556448643192524580377730045765848830025930279826583921766768724304892035121730155624038931177466549405594304476104289788214952277626432677834193208683306121801326154429048028698927195922382372529038042045345750328446099132019249874674327432487427785615291373273271991493497036307756126989442747761126356725191059105711108668344977672184422189139947592147126232591266848503977751734546058544735554868628403345787132266490406820963803809283615289282891075132082901218019174694995479273222746608393559556921892209693636434387910831060681062480348557219994566608616502216043132309788917748868568265313845549124644940788215585487447758904829648496484492754534967807657122973335191077108899846788846145049265985976785241601589713703569456775610911627727742015325306151025748473123060142216886498661710748830427964818485657786278647817427695490741150788568131870085411889997145001648993266794041691865662948556903232403520435387530958420748052939599540851811062435730191723479542368700819880654435633490959558459864995520973517)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [231605383173950818781770954948627023457707304607109088980331849118355591277582,231609579597499221881338235477820839298148205197496596293549594430639206476853,28272963871254851614498381820644858966975579220564221188657689513464081483,3451189148037892859902545361598827966617911409563570565697029276970108,3783299521305122719464814521470,28272963846573287296706835858694219923217982341663913111407382966069275780,30505942512520507678364206554197126,309521760131561158234909831,3451189148037892859906930178748483356288102192724459760194844244585614,3451251682433963015520360987681280875230960901975632291719682893032595,1897361056466695604218526043996314484098922227099939304414300904031450251109084317,36454819997761696738467,304684728399037254392523952,309520579377813059704204466,28272640266322180632555438937361786305135305166883925913913468524046855348,6899417279365149487027338838601697505335398117144886280357537758359896890176955390400940567509109187722620096,309522350481401519402822850,305892030851352330064145603,23041728526713354999686539709656260,3451282953649171551003496818706343095797851309361166679091106962222278,3451189148037892859906930178764816909656918323726881696264202103303367,11240555677692205372075712999675091419611147465,421298785790905728413972352108271025831702427032836568888290585803,421291956108046225122169876117125847518530058880652525166262496460,1043085273537101299241323349388296378428846227741981599787754320124609964012743139827085749453,187009079901386683485972620231253558800042207862870906597275493441064751861903081451302097,28272882960144638897984357331268314020591456054556202286094310204134141138,2297839182273552999923379875027,231609027349945109145811724028974217705283693259855901241650959587305486822648,15543181797192579949087095925066640891705124880960911327174636840947901106527025769730,1897361057901975758328538192667312608302889408366919660705273726577292934175272243,691534196964611781744907760824110498098484,15542774161088553840314512694797537902486453793110874362557400575734258181714125729081,159656301661702600685718016168226757363975720323526189135300531608367875707463158765235531,1897361053816087997843578069508405159675846301948693053694135827060744197524729305,28272802026002183536394206939719939144703317829318027978997471856282578400,513514817315246475962191922708586199299026954638525934912919154205434883248000535237374214837410021488294874892021226,70000267749969976911440583594277407926582827517891819893965733227479887581137520574463600099353964031]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1363502169242876265104402922653625159459828600397352422756041241392412747057251408998311442380948341454068542798445853197877124617625228634255602120573604824602135454659909467538139013439012917411176467170242234408344502508125459624566496906509478553662528878135233143063443861273008287853778598464327059886291187353842584901458969697799274506985445111377132655253270443185270334288962461860051565686600046438818395415492946101250287715812347958954207248481336059729698785857391280619324515000784321316760361638250363594323566354291711650606473306967438866691786703514168637509814300572947502948092425767946527415280099237920136399862589888366907905315769416216489199433140148667736964901534539751534267774579175085383144061428339835129336045401796021861110636290946773077770970781747000945447987892240582547958737646463005563975230479631958548220181244138157537186371780613977802185655874163394197856718645778772384666388726660843911249204436154709743105598639265336881838235326881827601287821536666305339034140313133352022249063138260240048986007148935439196389684376899386274263046470649589057864760146187742723770916442437124422338462974194578270385176980315047848494288031588139480173128033986374714646135612776317859100349076946366459423911330441418632373828524666265172770267517449242657555714897982456418066706923153530621436808853477918252728040010058425304503996024630026508287324845390775966219230883616429223667222111275926491673029025171251396751091665103717222619985645783012325540701016865607019839409414485526740596550474765438886675754168463957933922203135649392030655363380741895448456943356287829020072752446722319337363491843502676420345339725007938811314719102035469019557007538085237645158130249383285491280866407843076134880481414650578556160940579389936654988303304660129716618503841284568134476018521228886750457568338066035334756123488695043651111633377365271218674563698068144140456826070240882577566473475645393328681554754880972617587918786449798975535035161555947978051251409198112469360661588973971901324364308399819677623400320374158391600737129342224158512775748868847640212751418264450637179432358512480139693899656789244514249774686250922424270770076963173505705865606679957878386242503390556337960917256084217027486663421835921885902494244184970717449415694354022172769480581732623834906236270055005186822123131065940100310522298972785379536773778853347648832201748159479577398808377819471926818096704788690165995897614351310333584680520035362277529754198765131237531119545804845932045424129922093896824820880622519282821337995571355246962775034945712331111909992905764207896944340535809245757996324015308033939784472151016370385943404073532336128150962972312183894250479011409323802729655792948712891266521386616387952074269636743030249111544696220451321659366079818055995003508738921668614578495037515009981447239859311423521580837919945021520890801764797319069007853595064801701266125)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1812561849104189969186604658184,2990990087325772395229620809358,127326405927637433059856487995781430446270771845628578876704722189521602371091880667655825,231611567192600728073285500019131535514535919271943016373994702144419321360020,28272963866321753029157815202474582361019243071776635889152068463273193113,2535592586705766442863904206592,3451279651592063597206248358831371949346662107985431171921870127902516,272040779574428810957795125,15542774161088553840314513097267694724643835546698120736474349542342307414181726662455,127326405927637433059856487995781430509143112387816373045693525474349722357065846094769979,309521760077504773130825548,23041778044314926414897535674625869,3451279651592063597206248358831371949346790910569030373358030848012180,272037974930653506043424661,3050435381382128947448821460886,3451258265255759402188640162215927085013299753967947922234352455659415,231611678132828988654834461193289772838600522596853944027881013720176626249624,28272963871259070341783063401056813025872332208860733152848481134300114842,28272842465922184262353898939974895393563935573773939910449711414231969694,28272438079887016979397594271645192192882552803136563083196831014042480543,2535607095586146931941193985953,353934872534008014675695895894258894155683,3451289531850726809309980402748261103161237947671215488938982398930852,28272842465922184262356892826614250969829677848582262381854669866257362855,309522350283216752083873705,231610794709309763499545089953344460616401112500540572415189654708846884827050,231609579934539697656081412015923339275846879826966367271631045566737432194987,28272963882772981781235759368160757754353703778753747182780069594648555436,3451289535065804386305352108345920616221745867183256983606165486448602,28272141500726418308357572024173771185514791417626933855235984472937345010,231612120100673533752219126530316988095363546775033578097344302664305458556918,127330109599726008716443009851291746387890233601070362206249232695214952588304337817841663]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 59634360093404224948440676146886332539724700392332688004564410161225804304173517569515663935581334402262816418457195962077151763258697109193380417544019825364654743899997719313085057983045172955650586431423702283987923004565365354093886555052409273914716002517431791884264914090822475169281176532463142398117893357402244687709737231197487905004064694681932956193169665319986109196408964799917154714779926007204799566091499278056204830356893187737013485939529266088376230975472919022334431533407168946173021774466390031161725638290412925995331077761513867381591883402410645929851525915882153238878942010208896088510921086036645027314349474579365411146164142991728090182435545929502979037463575746320561146730245680336045525403960919013814022470541408310512504227327818034497670888547379823563584059171513562080735271496226589842138226230939876890195733931588752028164514932188341447732664934290669333331943282640600639562417545929529898686631206782116524683092212214487564960672177931947155421382960780597791577043268268852266685970714194481785964509174408754230531183032238885822788657140647894175037704073403748433787455416442907032726402125988378661468120925926690471355574490370772538285053395158980493566095095727228121659829072672932336368350589990703407600042840774651221884885113302964557558227936081273288057238552275867435276209241140438882200116699580474077642899320343671759923457681725403664754281201298204934252777303675173871754538380389958952229546695941696417037670445678461876205264173453771904304816768543977232813245310870041007076034027958121179438535903361684457414880244784997535354945446601067605480162517886439603450933088070659801345006081694178118642155562973334935949971038991119186047820983486346312158655733083177175602509642169643854700662032506881755215251727257763956578309689410906644960951585482633559971278652630380846088409418629099312320115561839823649913012878009778657529443243773410598081794203620371645907592056567999636389626959302398346618441366197161688963422181529936652927297419678032279054359327196291501618636335751114044453388514385242987734270447167018454465837178272428273373965810302574300141391282023153576140301918845710872680937640416735769794720698995999319148220965223317142941696537300840747179530340931350546746201764689733825972797594128999646718154237098825749258915918882381686360121808341577545475870737290943656987765870703552243522508854223629672134696573365042896073836959494567152838314595538382177350403930067907504482549438970358958573153207186163252767870435765858977734472479206455380948632323564569021539685974592266119083224962381819442357724056788316744740705878030125791037346979606787773584494038898225660276327930174045365040872259662498092990645322053112664666241355127725899633808083970782773749798657947325601526965538169737127211371722031812771868802276016589728265868218646121018056397039268552116209592959099013937410698217510310997484425421034476965725428)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3451251679621625266664544873994854100316992828977463969363443928444947,15543137324888681558634421272129920745886809029934019287634247288696352704228813451307,84416119937478124540857959035077734446,84416120086082913803378940003684462658,696981369477859118168224591807582890799173,1897311298961005107460267712068810391191874456384047634451397181468859418834907206,3451189148037892859902545227794360762712363109772545840434283895599183,231611678132842153294090968841331497408291208898515341648053739746900405661776,5709682305021128614982271691762444252172267602,2535592584787124941598073860182,3451274715078391633588487893873809932840328854682898479143889585582169,127326405927637433059856487995781430428311839726106438500500152208618433278829337818312908,156175039006834094190630340430796541356388500934403045237520867265003481641337974654382287,421298182992967728709487601220233669523614832417253433488499290322,3451289524619407524442501823918797236891997551784930829382945843982547,3109815400085126236027799711959,3451289524619407524442501288635574934638232507653042101651329881223384,10013482288796625217078290592019436978678834777161253095094726427293223264972852494990830041903327,28272909926677542588360858039250673043143743225885768093901874927605395684,127329866336246294567383906405989428004972572993227437108817315702114112276544890774237429,28272909928323851129634668659779783739728425164146656089054141002441568503,28272909928326261536701057145193096682866936908050439393544815191694520568,1383071049788908313019821081604357647970553,1307904423212667704817401988446816762060648223683807049732367052321956414464083395164970660103,28272802026002183536394205112575256314773396645300535903593624892410867976,231610794197009887530141343250551116871850613137122540951413318163391910785290,15543137288699125748917197211319445911771118063352813683471114323064912964455408873740,231605383173950818781991685205500892688960560581421432303159427164179596062993,1897358345350019557313996199945746111131848904808482023304656459378348649350607123,15542774161088553853817527311589367999713199071039722341048256924041588920236465467671,159656301661702600685718016167824287210149274584710779335929337153206190402167710392201508,272037975092747905303884072,1938474340558704874062212580944608443412780,70159126455017872998844341213748784133522611548462,253228319048638126180440218127293559091,3451250032510031815497490104658415860479877966124155623466225477366070,19959792747151953893161249061417272,1897366486650509039845134695756042769960220911257941536549734148652094690287694138,28272909928323850614704193576543413206749373831322558474821684318575014203,270825949229279778015162684,1897362869031346128745510664063215239499818219605848127924477518443941701444972861,304672625551532422025130303,304674986734773856848261440,304677643984659209696981313,1897367391607530490690717387037525433243862608259005316681052702442168792410140994,1897354725080613012282060943624487850282743086424696783069310393453623279506338117,299849024472097779581727047,36602375889752971784521,168167464004140318298998057034499404108,231612119992888053756302580622072524784618157380691008031981819988628481519951,3451274715078391633588122429196154222846971919193214243543112379281744,231609579934539697655566481540840102905313900775633543174016813110053565641041,299841940706200692461285715,2535592586705766480247299551572,3451269786800914682903080555858721245130858562317516968895681838461269,304685909207006681148961112,28272802100058124957989964041488641550913458066376634980189079595381961050,15543137328507515779447693336692959506892348724017701255331912164336042381084626006367,3451258266662247029702372175084617386203201915272819838835530126340449,28272909933261971837722260391937120184427027579317173640547967205073236322,231611678267648463626097807225250575950514871601769765024908256857027150885231,231611678348528307845860178490758013399924617593395328964214429291473381110130,19797890041791246993900455308964211,3451282946819488691500205060842731383422254450895279027781924528861558,85080734143383199721572292067683250551,297423793991242603572081016,170161305839356538904511919130093039993,1897331202051558961127494878661182229541948436235966918088879536022084799805272442,1897351107351089559497843684440651104878843964915739753284097931010885396787900797,28272653800602990411950589112361611140450273086360962625447671201401155966,12683677967268231585287015802782263853383431411538805243508749923811907403394418089542360291160454,15543159546112539721561144222415203705309133459110471731094020542341175138110468796810,1897311298961005107460267662942151212774439905225154966101729466065758683877618070,664302966736151836816661434128334300033433,696981372966463282975254021078151513256347,3050424504739119251528302047645,2832481768008691151386056274335,421287737797594343250268484851389001262253088795162715195318743457,421297379523945599214349764896995410517543482123321590738758939049,11062476430376357650648380327214826370832445867,28272788546028849961074305220904564236957022447494684639510625002039030208,28272788546028849961074305220904428114040151291460159313084574851514249679,289508495881836517408888536826940674061289001815739495886956218296649647403495,4697642927612399199643550853570216374682404528599765209461363067889849605344672357884097105041325359302324735]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5504351962824488928261650173990693921391486884970678447925850665875787102091379734924134517735963213111174683062298503495058653939081033060057841110032858079443153312442715925673240449342863523517718377743865866915500579776896836809667375584252023150559919145689324641403851415495328047363379286380254639366312957466384418961783194563195234525912422471217049195199238794265591258620722213542928811893682914012405749544492438613200222315317615145159067567641045085352461815858630878343099460272806074483214190022530389880740672078719355873433450921348872342467231719893803236141238365520273782299608429240612121809618922945178982668988206449982789987451596522611111148533575184812650218645885130706573429211739971430401098776047060069066851006770229123328937396047890371147369630570207695948949161613061265096836403078889471618422431836210473300719920808903941241785228071403548600520089687400496929316380488260726671985893839641772740358674955589460385829253577276191818305160890562787254134774662701447130911888688107093728802975664282705223793302126511771075683571581616665191448289555371749717658279272802764067079686902697821879576640526532465762171028948939859516215275679958641151214556330180937915370019046422858627165564909367196854027822364301802239982161058025237143561690108023002850922194847415535017003535340066914415439483046857670102933185368646341781666913112514725776239243692943586802747423100699187083492840019054671424998434224564605484016394342990331330455717295514002863545427440507388237213968597196202689595279292571370881563629870661874764743403536163658704751486207910361298408441755337458329810027117443284950143532367053210788184832347450510985780864670004717463499537453863087032013098984122245740550842084826282893856010503483446827055183640011254208686638983106364371953652858735728401850683014576133560391068717103793119302816163031789604988665234894603534676397550071878299462402560692925230373810247299487314689112666037517658967350933758044529170768883178566046896210477889122607257272017259770075383440359157652207409588671909017593097370237586310059648895776614507122541969269315171503340957980492736072274561980671668303515288654085166592535599343945218024553739339528232933062009897865017987556003351666950186489590303150469185084458674071301283728004515278928928289102311962753399679107812055642186119652176569007184925026400193685155045907450412158861513810241398365717828575897136292784794438765879716340474031709948422095343236625092109005061547895350330778507897898280294098297458872550814466546356819187048499893643839321898693135881544369981155923503024764862694551625562972011569398943197558810705315931461977444244030153597534734880377211442445829632251808508407543774492518521604598567921300597458616398050264580606659067367248353631719815841747909668663518581432138247980248655336235530194092720439534909380573882236714058504713550650915132197489260803742884351109415668788397825756539117384244728754177527290728828760367264575608875359093302950801064391014807143027347740279358278461114427710458237571380230512055343568060328957129386912425426037449469538269162092343239945552304303267516)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8544730459006614336523012912440033251674290701644907647810691369417811673096770122906285237908158,3451189148037892859902545361598832620295100509817439317850153345626930,159656301661702600685718016167824311774981472617652227749640631706105454509980669285741546,301058541308287835116975095,421297379523945599214349764896995248109653401609565901942116594685,3451282949229895757888690429543295089131282040776318985721574187086847]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 17927181424449036160123257771179801895681888790236264283372064820684726739003950443120706671493280456243360757687887284453810240279666134490543469617551414098178463566272437237243553514155243397764427629546387049609910896549212467516449064655316807428204530569231591395580635467662952420536010689386498258062938319277907519962931287963256919199477642113299117912342418357063713841218887342543627373966040743092593593972103050503156708478072261657564417701137734128676235290949692086715022072323693267111420537851628764781749811572822380927550175284224998516425714997002305516479208236068510804267505896310792760859204708559236181317406933451246873145385026596923695661842124028018368830971043298246344678298104567812821598772474365033302974821939793268085537583633605778315976299405672159265153826555736923060893399778029330309898843283522503016760088160925768721186525171504440102910694424019728101694208505048446907137287790980020780571468657777089052478081624089677292442626653367308905543188681293610961295449890957896551653273603574053495331450989566974238786173834042358495294667575652825919609024947613916147570210336570780930627857400667073610063539279596024048513721195831353884207529776451634353057557691037955870129047030210051825401098756104101136138573785814688664613319234890602603867755351807986127724084694384289406777735785786766343089287611903973323932195459018367359101170520099276899955828937190863989887731502447118580084406650580750598756896171516681702649389384721147037731709355093148919675697531073833698586661866393192166097452256006073998953693433509458459269058149627222612637538612702916439266505097472661108862093220487988366879019271087088353621902543351474212686108118018015963132835209902412992668494828024435373709228307913315863636899945215889868046687831515657911447620470984279852752228468892191771088999151970236126452963537909761647923064125247643450884446831595293377709754418837097936023905342313959506467064928882669341184510569473535560067267974304582716433849322068888979509145604221544735299193106831840912768983821010054765474813807579960046378514151350435151637882621818904809104117556313122479608010995451274928080250331106039099761445655865174781916285579183057755836392647190537206419108436371821945794044989228033908132956763956812683638796885241081085467470199794810917799071888756937534816989209753981727842093723331476776024766175084358542563736389354418699535239267862469721625312361052602134709549713892474663498318845296892724489316078713574071758657140829445279766006800138291086461847844568321687057896196901660056233438350708745813001236240117404961209143043361220934144597984489324825099319327362918571269254035158368987476303287568957092891242050938605574387136172730656789893925759574094631033362712792248465269591122659939728486663301864261071552)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [15543055800924153176002534094012875424057786107823874512450131922048533184466107249664,12550231740458559401775569925734568786887214757946225528446136386539485821734516185048147041236036,231607702214646525357564572480655567583113366093756658961561338383422589252684,118395950399195983826317429840086650120174567568470,51427902773919140529095430285277740247760425001167710491784393,3451189148037892859902545584606279951924142824920753292180644336776394,2228553225847373309856448689355,1897360151951143293211973223393355585326727780730302592525207226371073229423129806,231609579988472754825459075246137588455410549525615816729379726740735669843156,3090490882948668574283044218866811877856034974642275819037325265689524689867551980,3451282942601178239618332936433124627232019134443923139662091050562797,421295974360406206142762583952882449394891474376692401694020220142,28272734687024206109202192703652607419534482609508221039408290222203745519,25317301313115492960526698240956922903396638512292785161749188581052374144569683260668,28272640266322180632558432824001098322600031218191166360969540534206215424,11419228463860813360029117670381859707243476228,217629966953473944232965382,3451287890162647343219040152125897654532195036355641675701643631670547,70000501418391194053991111510298362775214441867557441251819218473569792323705196560244138607396533526,3451282952444581016025600467593214865352839481142961929402885776618834,15542774161088553840314512694797537901755569115513764943184860435064982175615033685331,2535592585820304750312342205780,15543137328507515779441106899285967268477909268702956254972369151161404283720163407191,25962128096456822802569696576845144,1897355630479575392161727417682253006750244483274515754868630722322760705894528345,3763492480381408793662777603419,28272963871259070047543919554806152221069702996001369898050569675048498527,3451189148037892859902545138564140763642859239860371438570675895022944,3451289536470967937671775993240989305580190161353482309605776524850529,1372167394162017963847992138660712724182376,127326405927637433059856487995781749301142513675492515485408941383777292663946322916652416,83315049535362499553682164623766363476329892328838,144231623374467984417060328283101476231,3451189148037892859902545138564140762668808400451377640716823224399240,1897366487975846575878745904748351200753411317515600954167849962685052093583340937,2387028893689268060276178302347,696982703574019451297827327983066270414220,51428123453277025217091041863591477386504078221939031705826705,127329684492681102065696098955756067982273792804369578655978698584367973854859566492431786,1897360154601912655975312017440251592503692465098016891825388084355488443687777717,231612008904366922669367913806092684225944852771509088625186410185282320348667,15542774161088553840314512694797576818621747836612359076471172883132549913427554809340,15543196608629119373630708239209271395992163417364919319222147638697976029251517036030,1897318536408348134041350211956924364696466946708174324951974241614074181787596287]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1547987961061110103659771736928418773241826786880869542843989439006266538774719988442269209057312093815267202329688979738497638330061685696254822840994023549818555391270185572218753283345968462449273599442293519910902378289052399928315836555166941874249034026874889714962861294753610617444151589096885186220125726483451267168642495829181107213780039785497937021821879227587143601945722774729878486450011239389381193373805256441325340161034698561072366359352611197247848751741336842609865276139956465471722721373585982757460030719846521782478816788216238037602926219043130332674345846550065469074667340431358911607209085450550982055412677084812063458559054981972747596025020659219920723126746189743502725981228016279122790014506220659299954881107871614470378521217875816116766620150098440376158530164442170532455240254985878763292726147085078468680983247872298630289127464304585657322933872777852016320215148486302136574468710520473889111818199353377577666676451455490998500053365618705002961065038448366583396669359428563884106495700831277224612746282528924487546767880260669867938235252427397306448538759214635767457531423831614450538697083531221382140257866907414531221842106699284086660956955566047532572821626313513708963840047478283572131959684472689869275779303409977503577004277735657804577509152912850914258204922885601053276548370118150550950318967049656515610915588067825256069499497593362398759169459295746081068268735373145019306479734525785650957892945248360172441922281192486224395537222270568476718613425630562057037134212889015926232276763569552376448727421670548097752625050033091486811849259370647845096553665318237182285836676296919214758340491727458726280836632220326344203399143587959018714894946542214028004176890514066467031935422642624803274296664517284753088523698436815096442780228826609799503780346985977249688513871092182727300319808036664626399816922209109034351706645700168084237818575562962096907636515711179976323210585251938591742753974678174086327264853815605147903553336730130124097076670845898191583727471210744797980908965208752554943152245220463771326989041273876727626167472369136375247371921121528436992827474838543432814101695333665201251555377534094183205477468886899156967778239246787302556590163990697264551203957023906015799489268435039628272899076552497286415988111351398998658707531488029085359044117502538061426399767324463188779763624227975529328989914621744078524018196220644966951883731449743967075525241719891623867564845981568838080278699228787187362314367169006932774821948184706459501674413628806462552167079068316430581776321223871973242644655984030688926401157047128991563385387969671504555162477656453275110366657601445806416678401989021393078284222264593050686724897563382579572328541355307231134087069545823178182198270694460667393936139858623609126192048657017733289221686495186051894076575120087434473439212457820038845053783071764382779315747080157172264720333537677410098243066179802815801112827855413985276622603331749190)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1897345678823735687019163262328158748530771347460623500162124436120121246477465097,231605383173950818782065230023127659785194490619592753038287520139640510363146,231605383173950818781770954948993067965629871242928713383022999877893202654731,309518217834230865248106085,276871021986051799087101542,3451189148037892859902545183192853750138910238423484634157729369241464,1897311298961005109108584656181733674988823671427322024361334690016046345287382913,3451289524619407524442501823918797239001516763816004945761882516764546,3451243453906962731471550561730310448527381386454616751835895316100995,28272990846012867978647680692782201076712886474921260490133377044106721156,28272761651906382595527943628210426376142273667436930316677850209218475909,231610463506376474880216076956648675262566175011927435515363386577955413309318,28272734691959715444888148961195339356511600030292507776105369105608226695,421299188334574438738730554812001341457716306534279271099441362824,3451289533659439358434889366585898982794015730613074566134762503944073,421295974409446063450471027420349554263701368252492053603895490442,3451266495389526079022511586475273977657694072816830932946585579173771,421287737797594343250179314545679499395449298810499672285853792140,3451266496192995101152006724246255023828275374077932429837981996824461,421295973673848203834844375408342981231552960115497274955766445966,421299188138415009507896780942132921982476731031080663459940284303,3451243453906643960425698159133647337246486694615652264420538909472656,421287737797594343250179281870595933454986335808934167006361696145,231612119871574878383162417673323246598387589481772804832835100343246997698450,28272963846573488163962368232478602775459876912357369150591180171388401555,231612119911980235958599858235707282022670625186674938358031274985680511711124,28272896453282008931873903002015600081888758079550737715327676366779070357,421299992195915426695535873532784350989496718642173377774861170582,28272640266322180632558432823733489384205672246401143787135964532996061080,3451253330951332998309426777836322995768363560299355115861980581476250,231609027727405755250492040562782971686234272401799467819810961021304575375259,1897325773413898503065285097373414898086123014371448732467232189084777416295200668,231612119938956637671323710090796025174802332583924474747752136123410415892381,231611346875987322019548093590019704022327831743985211254296591366815447529374,231611346875987328849132867392750981542572459952977442003438411131361078556575,1897360153608088197932096449681416040796753597918751223689978392898430208996292512,28272963846572282960429173989771946303890621040405477498345843076761925537,3451189148037892859906930446395538693627757891293703345380912677533602,3451289533659169639219696970146827913717237276196757668049258189961123,28272963861383631781619819733226691769208824527748135347631617497579665316,3451256618947438807735904321100834104250531013566594294348425251272613,28272963839988859126246240980188897417689744463410666864734660586626103206,1897311298961005109108584876902999023402490120976528398092924434326279418195228583,28272141500726418308357574582247651419232071994733765271389153379363338152,3451289535065412067446890440798180879382795388032250586390886484293545,231606377079347941569341910921763820353676450396973817056536276960416506329002,28272761651909797338871993982545914925987061962488911582480414456210012075,1897351107351035639604710250416594144633150785864100258890765705455696047412361132,231609469061711303741918681694217309734515092032976568956760935694551924094893,28272141500726418308342606247630510192284253174182936097046108617181509550,28272586395800410950223606356475943746506465044596230035552374403735238575,421295973992607276334949257946879162878817270308195012369955698608,1897366487754747972625291662211492718388201381745418973573448511842764513533409201,1897351107351035633018272843424355730193695471119099899347752530817598682949760947,3451289535065117828303044190137376076753582528668995788479427232675764,231612120114239079751311990840068507742028050737210941750354352512626645546933,28272680706242181358518124824256119909662294992356323238967653438462375862,231611346835483226537568535893182960680109249802611545611535006592283784263607,231609800844344333591599024716030096470609588988758399756039872737917193697208,231609027646524269744482799972740039113935865585438781666815371682331049080761,3451189148037892859902545406200323017031828239230449136363720337012666,28272141500726418308348594750812481018975682059624129149220195580758996924,11882813199100375711498403843492740010408710095611822647743852556843952361681049459824363227985853,28272963881132700287476896775339956357001063174733094172772628861705009087,1897366487975846564361218339777570774590840765921860645915275280121107295665141697,15542774161088553840314513097267694724643835497687488174842320102820174335968734623705,15543174375641593264689875752503915113953980432811584348675497154074013996990118246363,1897360153386814379713900890134616333766006752883218196028120879488038919892023260,34015257186131936237338379434528975773825210377139046521044881972602877917,33797822252425529309150,1328616569487384284585354351132468401584099,127329806013242910510278504959671150803063690345716070194307301709649719191180006063880168,28272707720496525482405996204759340990038953268355335230367552437975529449,90620862870824449683506980635093274572098660382698,231611567799206110504212292981845826044874626640101497540892438751958336288748,231609800345539241099878671896637974072287599685948045605320806604336207771637,231611347037682826541198334355377826326864460949933532229695314678182902511611,3451289532052452274318591382600469423347984318196995772700059793373180,28272761640389055897812695575832260450208639329031292493928904072621209597,28272586346428846331275845218336040319996026571095227217482122220000262142,2080019178099950962414653894186683975481343]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4017855532064782673401993673137370444840326619635754636728626914462812521049623988411092795086612343102328190331089121223640241861292316506900534714230911787237789718079630263449323108585722795303008438202465014711125005276723051972708401515451956618542911959281598260427051321603569367028578665768828041092421394723624616690361310514293652099291215577351231285046517075448830907399387971727856279491758545321126653753862786842398476876355397355829520058950286051947693408550740785572789532592946036196305020618211766264253499503120486281379474536130589617367939021852355034426075937880890223401065237430861028080318401254805591357300495166393484769955747490691040924120584402913397330048682559655043250851281614398004561545294973870822406621914242663481269915767237158168340024813478279254439115067086202082746740438661339601948106734296924302571159603368622263012410199696362381952323416467175335759328956904007228652931248773839666556630193862747001231168667941603250899515570179937093473277534968269262525615354690710532680214295847238588538518456464674669629300287828195072592790026953917113603561207377203432845033500561465875011564561074567196683845372435905544776802845674958421312426857322903274403325789212274102611287423912685445432547919271535033530886758996629810350127320615196167349535187786747385298056178534173635933423902696593618123296073848665978853278159258674651568281176984558964825031033134427114482132283949342120075165120866577007678858896282346123033065400210137371552014019271695754738578701401011111991490430377307546545857175427670495790222402472766352401034318075246146697890603040144616863977679978045459225811164479584318699239687904942901004190056383626782867748873086606465479351995236687067230787396960187465775438150248003515296608817142887098666976072781331633156280807421781615549453644942207672744368746732739457749673987408761583445866039101694876803608097015770040882749540674146652610605654230126052857137057197793517663271376133990159050291556370847236674129656406047278055346007832641359852889094781445435037239571267129467599350611240090326489740299432245830105231294066479131277623911122057063379666440098521146504681714854162772831659277207301662982733656113135317921624625024505284836472615173179461556764557433656165141456456830733305264663916366457464417089990333703952544235828850759055541780989216373765884233178684054913163044374268405532355356135361014140258597906213408161363551684947113053232980545924860188007805607152570151184652751041540476748289730742913665283075411679026760179373595316748614829412733734033686865586999197334907482160873359190635534426439605945080724875445046984293943722053393129295647194902198691833610607761558127237042235234968137379384241075413278104083201195644466917219228280152483075890487421413869851607908241395964894323345738182199643581240410630319092408488602134548934402016841187345127262653240640344121396645215633669773440550573188569118839891138931567267332801747273912306237870885028965554976421599782168143990472041483269501673520892240502803588260658235038044950155556508287887330582148415787224822467651540128356155619857678210695613487054122955249)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1897362868810287980219589319182081015015829997832477186570163840742634782991857674,36750094003724708788235,3451248387005474494291447949689233303129491886084255379277594592983052,3109858921414632362676747089933,3451287879114850203236459133671840218228452002622272721308025525057551,1219712916790592719588765359181603856693268,28272141500726418308357572024307575657372374155026978748713400342387374101,1897366486429693614772605723417268896067972507438121286875707964542268440025774107,28272963846573689840387519535750076853850477599565281313105663296609204256,127328409393866293904654469037599187464268266875133338114869299189494443160793106449971235,1897367390834440520287570553576858932831186774060287286062697845146070507293259814,421299991313197995156783891118376463350918628877779643397106317351,3451248387005474494291447414405994385282271758503646230785401694894120,15543226250495252541646427525858617370118699595045732260047102100344765492782133393451,3451289524619407524442501823918797239001516763816004945761882516764717,3723878399419406489255348451374,28337333719231024773168,28272141500726418308336619936611629023680313813245309833749013542951204914,1897366485214446991330602590179373101236319748816070778165446450880355928103991350,696982703330798934585419080196375429757070,15543174378357458059134058354191919042523937800882688519645229096684160159119073097921,15543189163555104066572746971169766668105790082891258385962674092379277254355492026570,28272896385815518563633483888964776192562521351197169990764067751067924873,84416119580947766449317699961996360089,15543189193408193811797760875887069168566566870006693406794286477725979869597207378331,46773628245162911208470053281782715366975487359391,1897361958441785164376354816150728266877060687164511534798567548995688569628408263,231609469061711303741894119855541789722620066957220178249824324483146765842890,231611567192600728073285500018399535854138686133093447479706476630769514494412,1897361958441785164376354816150728266654009671060871448550391816896611326555470320,1897361962085961158666718856919808248115894432756277343034663157169174397253106165,37783490024808610642423,15543189163555435377360630594374228136551270638294359462004289054973745575632665885178,28272141500726418308321650506091267245222807825461880454861604921080560123,127329805872399923706247257096271476625764877044850982663131895033250596355602744079333885,15543018717599967619979418448863696392954667869635657066006208614929013991000560122367]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 70422699256614698173655558968756272410823984955306502385257660794094322973480308478017054105757892063398777294637614105160153201070124690249697744132612262058833145576918230056854026558374987145921378332556529813148500515841452546734203161782962989456242942601049475838894236947491106398089116168341597483200517112059257427509177505952501517148365351447940344498792224177045278982049274771089004909488994468921685519408646197628274470879897717642364990325950289894506778237824019592797774339199090352713616590140982613191572570808672556308636617043217745410199125465777611061918311192906964154807297252851572247261579115785492034691173631882830664372579225712332699213311118650384465326459364729105184853202421440756197332665398269613332789841279258988643666937953870354407659830160123564242871442353284982017121035943194128830074803258581934349365140899504696346814356117552455999025761550161000709312437271453958135460738779437471312881310772642883886506169564213766535151667625145227917286531769665850087507802448205050269214075514420947582942525522334283145143155567613277704784521587725722831324958807774552330419175384464798548362025726274075292554473755416775244486010613346886277726838794361365110731239917794777389879659307015795562203089201972532718683234188027570170558987292842289868773281885561828683589591524162201832520638496057473547366033086566769014542961219401343838404679599069288891848676686024864399113848348856738206134876913037042344560697223175573371117053590385246569953509734277123089103240508888751579838538347493741523221099111376362074768102705146318413832341010874905491720966939469544277160053275017252168740455156282306329662378859025391610001746467281882057406804698471779986541650367960043401496795537464059444684690738770823609469617737942173056624419907770997043703365429091608556111911853213752684034774697816362154430481609263046733194065053941121443793027748951702583351889943835189631762677061372614381686363987602310904727892011414950624727346241419093259380638750878540182075464379674905368669408420397442220563125079659191657483195062939882261374384283102690014751054703054292095900065850530267302805383798133509681081209493804846218387507980691642435477827376759452400302914581575919159373098912637462484572881710356337418027445766524989727936985044679990045203663530952144606689304317378428579358585397185330555406523418689763476395048035845153405677935990620476489244093256115182207585860616445555075552733005667859787572068837745986241417101499151110345200261209535932447258949836880634199876665383055335443855142986086722283024561990524857927991059431432537649363065051388557204268547138682060534399750510160112415549365897643807670493523165605678160988883485474670386191265732702615374265688678152966995824430043869360410040471343221906068107360670045743638233403718570768566528284503152045260525205279311440142002910906489717651204850073555437189236753380013511755202348141569776765480352761104)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [231612230515135109067664405589077187617923371546072931679128007547878364166894,24989077542822864854470062235630320,28272586385921759225055761614707650495191503706169177791075956019158072052,231605383173950818781770954948627603331532294568871126762372756806851387210488,15542774161088553840314512694797576818621926329706836530559941505349936378236703619837,231612008904366922669367895842774632364445315438770007323093350497360676862845,3451281297096620918412290513789645531318350240851431107761156014750637,3451289524619407524442501288635558318070875154530759275660472757795758,1897367392822466997396286075962840878277813081118095758157449209342372662008364031]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 264500094354602969592526049965475257158382297799786989111729548155023415388299157518970318495221135204159378266364759183575360847579989692975383545417746850343198652273024989583601482418390172936667869288840343524095957700588643987762660539591833071020410802300684707260373964941098057425096581976833216889042858136115789462338654742853100789940889023098354360388242295730572790078574791295469292202773693289782433816610907545267871864874865384392318086316430264452655329977693045107680628005375604603924203175699326499941095843317560572261853786872884461943570625427418869893908183286519710593094046199994670688761681933559561951634232053657300784880534464693528320257956791479280691448697937731199413159130997341504399271109663475333835474789857771325744426837650014464767005314481766058749803874392750659089820369750652859003708516338731603588110395964189345500497224417302365184493357884770962598180009768612273355020700006583315916380224009845943632542444345097311376639973891638236780865433850389737777978084221285514783630089086027559554552912852502013509610066514095572520439442998291433425663773422159971047716229270939805249187249334026433791912103805352955153411146149047630395311330699192646567063413948838564924971088003168551279793246504396628398174877708998882081764850539416937017471847731997700783523815165268561206298444605570999586007021165347600306459402967928547113205749272002933945918001810651790848012643054687195611908450814383160337296354686191087492040920389826916442653751570239800324385882402462633416783201356417966742305253532606196925836612906222799702873035466704155379238426231267150198142150175619045008813672410509403121570551581856159052955132523362988962623933860217777312532570214142307516410449434297167586261456209838078948835989132822152308733616674318784972886310841650369401187348709687487875527656579127429431789563879795978270807429831159756474219593762151814295218833575268260123114232182369173119596475236291200161615373230408830097981660169743116904363414896153676778751118530002420029149352265517909417864863068583586232951452074236994854562171607876334636785518167307016810749606686093573724897980030429242411421920797239817392906777993536675893542795833340214310792515659561186886143340424985522982833675090255760528145215341497044882748539985149538344814876119895410773063510700472030268417858071174216097605318154415898176000161528543616284693875040353740180644383797971905481677766531263904668930492831621402525157622607103134966523582430786861795692859447343847395585330180144356890881874616818334922928359076749992107189803435628272642714396856737817291139682285139921670044162539187502743903734450200606965250816009781864637938112080482935816765826416152840762138005182120433757875541049909011501671140419247322015949629018218072114856592)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [421287737797594343249822404593263896835616653162898818800691723267,28272141500726418308321649775117441127785718003363427429437218759306689541,28272680767126653497470721497810337664099294269795218806933991198668635145,3451289524619407524442867288596452948994873699305689181362659723066390,28272141500726418308357572024084404850574137523567832470152128927697747001,3451189148037892859902545138428025822058469050671160756578738656001319,15543174375640157701446451904313400456164419054014753668672767755836703831912608972073,28272141500726418308354578868731151158739200692469727519494558836178828587,28272141500726418308348594750812481018976412226369860609355457681805294929,1897311298961005107462678511489985799201487776600745593016507856121230328778210645,3451189148037892859902545138428025822058469050671160756563345493212559,231612119777205185191206477353004531092637078711674940211464434929361539579281,231612119831128369534622399354422558945607349880622181831558634600529610947991,28272141500726418308357572024485981618958834139500891847504973861596970396,296213834991799473751571870,3451287890564381854283787721011386845955571039071176220340013826850213,421294969116879210728936451953856736454947799727601005405832396198,3451287879114850203236459133666375761694470586834045536415265701936552,3451241804987245209467279285211012676666106810477163943091553571192234,15543196621294652628356454643969569193437440292704675264866865120184605444137922346411,28272963871255856367614830805088842166753440146035900995261611728878976429,3451189148037892859902545227794344146145005756650263014425833243426271,3451189148037892859902545227794344146145005756650263014430232632638964,28272141500726418308321650506091267250540612571349840377544979706568523257,28272896385815518563633483889054142518863842309765262128051544566650912254,1897362868809789214623826994966257361960781406614191495923947490927593106579930623]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1904213022400795598754640047245618655756900920225696136094218396919437014484593086181845941915165980094763561819633717387015883161426176381296307181506409958264601480519251936510848207338444293354238036239624170845198525024689954946810400243247678499763626532382349525608613780394610977489808106287715915181515507985330660257641886160673024386044440409857079927159754564437432262743401580861817590336970127260625783091524848755453743704670539635360290072601811157699329084212893662017928960844033993083414061945445224822713442406094828037819685131109439460997112354816928767931789216160131932331883797046149039813641248926709639212224758638766402489936854016874740080755127608476339471725658331861575407505270224207568486605164297520230642776303722797492011033682386235386624097197025756448161813543927291935142452743099651101097700918690066263881481949621122452251995707759142311788153467045762422426850989769747912727666947028356837959734009489711151914310877318387391765865270051773379446942137108923258438220310066208361088280379738507201511942479162899661177635587535398751209240426931153871258250598884047864377087842949251944692222591921619429783227310482436371466943157162454097485170507105655545945947193251891933190363244062090134172881341559264476099822308143554555991802404977488292800243923843422939841468782458887022487700138727609457897896660015088967468822641050164109683094933789577967672472405056196537054818150904586329981421291566073385539456998053493235188736839866804982364012771588414089868075931694062210306150715973115404538366911998168560223927248408393896429534529010186679847001109714498069860737202772127821071552278830750883662787606842762467702749712520249933327899197832327953458246758275707983016889383452940413383351154437039963306086409504200359685107734780002499828683749894875342305814294610799862923051384022120197269351995124129356576015082674207046694799094425252724851565824519771806675056397774470924244891545934195704605302726761906245809180992727412208687820300146218332066763244946399646889309535460529198167424194310828116749825455160667708619209914634354249414829433954760284227273266206536761266888442736652300188178652609241378445168161317061692827982584983483508909974066217524793181333509688822529556138419520670202715726112337521933857150910010589990927317530528270415300620880711300841281242754975327612033560426261193651578793769265750154425183683273852474854309469108972518301927911756312879748384495504306878345147783487009743897636759709177343678575897027488833994921390242647470000956800706151483273266109638244319218100285781709180253699301046966020978224897499147865488115249648165763645299014446831879415474792642871855672227358840663840866269310291998124779380996165314750141870789573417503166723306256188588244262331384391945440811921245537261535501155576351751228713964829170367999631292759143632674244746787570043292652310428904277764922940)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [231611125858314925636571275201071498799047931316557336043675820417879559651002,51426725805370403228738087829863192828669787104000459610013510,231612119871574878182295162140949462155642327939127479517559726120397893287751,421287737797594343249822404593264546338191842934460530507034050377,34978377817952538246986,3451291170124038411421912463518768886328931706196723948408557507198795,421287737797594343250045477399404587456860292285934885259315527503,421287737797594343249822404604564850432657996961409028852936884048,28272572866455512755955947884783824523768667113689249688791488142349746001,231608916922003560496791158001243061020661732838766979309827801699130830536530,28272559386482179180636050551276324586049791146444154904173638580645936979,28272478506642177728716666550231063527157770235010887282456195269815189332,231605383173950818782040710092646705367763081183995401680703881866951015841621,15543218835280621480331414460085595647662639255310090283693849556261897990722506997590,3451243450491802530673320949498463994898572988220961476157700513742681,28272963846573287296706835858694160027539878275462222129409343201723301722,51426725805370403228738086498201159278064413357004917014740842,28272586346428846331275849237956159357064083502992008549317939231900876657,3451250032510031815497490104691090945506300533801377851784129601093569,3451189148037892859904737926265244471134774114613702891946737860362200,28272640266322180632558432823733489380217663740492737741697760196134453216,1897340247425053167589713166346183155925944110802741779440016303079642024553758693,8544978979385141528516101730352206039825163038151446333320667296781456780894682020831340336005118,231611677620542276722306131903587971841741722046916983629780860826301953753087]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 49972549563961786167274336550641247880152394853099839260184923394023313284200998789811195388584015678771830607466522888403778049266318961105501442607708462578399354797314512520831373174061994325641495736102898556403676334303696903452663540495852978505808738854226583445824568643378117312525474802763244883280152973636176035695695008213300147348105844322188555387599274842212699666476293378181980476584288814674502482189503282190488613379817130231036002151298534660102815514323649217111395293849356374678858903014119940105581693668326442344701120112142609890140847766233796914378988599693287818013783008650352857986326633428807158322083822915443005969299433561021903569900101507528723792237598501612591345181915454220625345532991704836257884792690625125231797092989862569367562745196209266749496450077976185314876112279011637031350725755896728604177130194747382160953591456650558137470824002185989543714599522605560929713868058266041502543715359942494162469404465777177791994431750245759998373822270853128701861064322925432995515119830909576664156687438847940286523302628517508124217561566411049967163563027173086567651721083634159773000857975497676030986341597994349166514101422520517056779531202172912833694328028586345922465618478138764668808003583486440231252637120904037171794853141593432752806230633386108745075874175584789942030359569726037936808083023917899318374694562366284576947265884363475443691768204630090492872125077819277157411204649057598215487435112419304184147778843072542710697181923639445269994165758018815214964245883227098756960403610935137109313984927107095623461752555446721921051269254048986473778119157301066361481191122483705336958758771949311739595664199822887272089110086149316745594290773416682596149984391314695353729971433302211869284177100419163071132052207126420372142521401052150372920776666005528810830163916129302944016261284656409679465747514113101861250258959462267913517302649345279041755682563324610183948240252957215287587076722969692790785763794062295590223367742771029045592827818860921284499497311422611516115348594601606215174802136069228527108940198082193425784470269120374780232026655819861156553458649040683864984061527049910423408274585167507240084526741061985279966202042876268374334735128258092238496772499562384798923374719478291049100512940868925946531514879418917452909634110972130068863955321802181382886473785023534479582579657799068740073900276359543316772709804305688150441355180589861769273805971251681444443303365965994246349931468239437110776188468781154700277965857104009930969667212143697576940968119660791504844580174149827058292423706528664878912840684338572980106712837655498978440414951944478516194545310760771018572704892636845268602682696383488214855012210494641704558879563698305163449946021918386955381592595055828906026734647664366298656447294279423499457932149227534575832473623352474758211060252798253286072)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [102809329015274875242111994959554574350237828138264729020480717006697598663674418859284683834426409003,421287737797594343250090078889800350480319105787805528799139086537,28272141500726418308354578868731287276338266746093188681726532684956614865,231612009335732651763815530144905078592759591652397159188271726334466514501842,31436639010990706180307,28272680770424492196886936313130160104882799131861186372069119410627166420,3451250032510031815497489837049473480221919479726610468064824078385367,84416119937478124836131962804973355224,28272141500726418308321649774002392984806188272151172273993597426158813402,1897362863067482330909131562799058147101213651738664328353151526886018202209632475,421287737871160116618842318621274804387185583261937987022092517596,231612119871574878182295162140949462188312758233527034299725947951498342449373,127328348774391736163996992908635502992551164300148096084118787408196973034397645053116640,231609469506571816514451035874191695012611251380480570727918571004824697192679,231609579934498554818937676002426544132238698523792102754251545391041961279761,1897366486429599194068169839704124086735896890922453363015648293285879723616125217,28272586346428846331278843489435695509538207518474633213293579834259423561,3451281297096620918412290513789662812499705490058723010449796333060570,1897311298961005107460267662939157326491912557108192270437357623761726563905585638,1897361958441785164376355110425800938718275953225616305136818374743752515794518512,138851041623097503934192014362629012492940674351602,5761944996277629254220155081430807470727212400776129812924476016323644861331529393070323322220314758688293375]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 26813810879595238189636452878845418389435098329802869442269936335053692668902051296989822094907970513732801946560748011002487290899893130675646407622754093481245167426817739216801344902852289265838314802109873259935420535487170333922015989079277955889170159397325941341545460206785213228887126805016957169872049072822908938414435231714527561048020447676569841246399955261624476779240315044494410622006658499605628820515451957519280944753797785362126076451018561508089032270209819738618072143156278088538011057117642509859013291255413517078191902871617003223096418004421472607205296315624711218140316124120844577091297910182649052432535761523240161080482503255180431568027657652464079386800104149906917171570714014945596381631425331921782201470667686657361320710137756804910756055268940328583820510350790576823321705356495007653360691558892402931320237781190747687578330204159312441576987948160725977066319211130005943205305465183286067745399309122679036749776059118208438747902251163005319874659580877007294053633981227507852388275682364591353117751221283408872621359883895597814425791955094994598225684585824526097715818546088796945891386280208435224886177652681731774928954820118034085115901312516595895728859840046912197070892200013390415504620221124518421224517276550389320304110495107284754467395431466986401520537575009772157906227623682944193440725769195997006068430334092750158768926161384604696962391191928117109546053166535753190535389306980734659349356577917658596072701768756778179641839903514896314004620780430928214421279067661566374789877664495153666224174915543454270392702957227178487046841836108510587903056394450280060807561666312258362320849456185859227081216251705019221092936690228146751089007862693984614771377951538734862513866269197424045618895466235299474683685952848014195706214889137356647608511194894190620629335998685654224500716480937112080252831500508152950341668165406756223170432605807164781380605613979851884598050701999671850231613463526625355105869605931301984881840551681092766836096415395714655407633823546459578526464453440999706169478333868169909248272772773594935401168991291798021833362760436535576066267566484741065029314529057565277931498151646861708815376270321740454032431685536160338230807079185905788614794151410919269111878689366339643528082986723700704075654375258512938424352817378834102649941149772072203628019916636578244013807671243639753219494190218404685573770494835951904534291968358850284793524994881448335131854961383653367761559749858156778531301303051312592765600900472141601428132287708464190758479263656551564552313834787171378521195854944438373069263385934371879160121728488698601247167508375837896070497057723426295715764218134223864292214434034255487649681875938145126797031290640546190378249876425724141140732125965499246870980477879258324946322117053048275524282436800714798092373757275301724108906161881402687571455251170075801980553511043728520222065846021)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421287737797594343249822404593263897093108181334257898386180915805,421287737797594343249822404593263896805903674220584280183819321950,231605383173950818781770954948627469527061105981280706815476881134335598314079,421294165647857081233798680972810565784489460976611166520387846935,421287737797594343250313086341785656711730835897907233555649676056,421294969116879210728936451953856736365795557781386516433504322331,421291755240790692748385368029672054040571170562285116781038420764,421287737797594343249822404609880464192969775445724809657815155485,51426725805370403228738086498201238566673513768024334824391493,421299990798267520073547585927587553331542669895621439130439009100,51426725805370403228738086500310678490095487473410243309093870,28272963846573287296706835858694192700628628666586836041438788422733153263,3451287879114850203236459133666392377287816717046591162133083535459315,15543226242353621267147632534991662914772205716487695551554019688805829875197478716410,53515433095581663548877963960256582918483329107031758022754784105795057926514665290375128848575977562095839953919]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 66637949407639018448112318568604809987950764650309664939350273672997229908536738147941868481846157228394258777437525188568564234889127949488458063931319061422642435041198343607641621999216465800613679055203338700394771346166593981572174642072625677757956083970669303632401002807734535336409095705370024874882996936676409290304785498943449626771002541392382786651146236315546006690471874236295621767191809713589447970245385644090037437230681147411389407704404960661389248294378451497246335993051965389485645218597025852625636332228016086168570114567044829458616219507523507272599366699153772055945197011860536120040936083975633367026041081137084233152641617393258607750182449855451353212760379357268496558230150527969718088082026342667776626296159220862809347174330054758731243147901353224450106737813089004912134621955696876160098467634369878986834671302151848403200557299825855446867146419083666939162010991200614878009345976012204918312880692107403016811413836581092863291592392260041268772772362442644443521927831545840198866710140458230766366442047484228276556351193136415755147173554607055616021614629385911009294059588044632162409136513392508451720375791816504517615915215427107757755419677291208133649995697528921016172904169441494833789599325948917154799009668538628010128057282111750003997433302364862588569763845779310664000182132224989799450433751622652435590661611107201088171830038745576704305059475631074472148808959704148672393876903560243186513791518425509913440508062385091787837336563789130659318969029530547144274519190139725929109897486359691731657149137821835817571957956778453303538239637099621842225841429135186794116916024959687953426268002014785444309740265482428498134064174883786344563986282350177313536657946916168600173769641958258041482223551865255539564381660270840576755350271075352046758051614411832258804410207606923558584074978338704595187919004150311637784031265888751731977417419929103868859058418666839654878315066412187473960132804933579093753901489221163759427708128650933845073555684764957554640420464248309531596603413785912640731153627340366979467369304842346120966265043946344082707328183718643209566766614972732632578946519731902606060467245451829458543204785255752427229647586909301311899259805532546152203699769329743647370545076921651945693337911859169798236489155045240222556256670875053930793047722256073864563265820567864208284138416133818167663223854599683407666092877968340533463396783292530735922068936488860874413486157113568495302484299561309604208129857685320852868538383650191959116728692299095032514927536430978355031608517040858811030843699399868659666137493933544503449266069575482508405911714791441185089519208370803751517848681303523423242766355638306781045534759797073016071903892771922427138690826409204800657239540055182231944866151295795104106386326260825072863269288200389941140969379021448957088807127310171094314978390311955355464049693280709378409)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6277676489913379300383067199487446200935597333618764301351]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 40 s26 17408 (Replay.Compact.unpack 40 17408 2636423255587454640130525168954521536101141692076198099347794514841564152750127549266166477426226279704646854628153926206430707338659915146774283707322809750534026313902774498856223197875223332918298452880)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350746029950126180906115274572954589178984264519273938944 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17447
  rw [show get s27 17447 = 115792089237316195430350746029950126180906115274572954589178984264519273938944 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have bit12 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430350746029950126180906115274572954589178984264519273938944 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=60 ∨ i=62 ∨ i=112 ∨ i=127 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350746029950126180906115274572954589178984264519273938944 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350746029950126180906115274572954589178984264519273938944 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350746029950126180906115274572954589178984264519273938944 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=60 ∨ i.val=62 ∨ i.val=112 ∨ i.val=127 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
