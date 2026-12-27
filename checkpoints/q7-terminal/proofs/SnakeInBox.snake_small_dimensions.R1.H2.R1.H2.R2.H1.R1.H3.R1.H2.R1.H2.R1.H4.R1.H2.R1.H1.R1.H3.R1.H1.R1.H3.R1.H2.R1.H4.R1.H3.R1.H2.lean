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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133315338245) (leaf 79791760605869319544422404))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110512261111941))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 42334217707533))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 95118293049477)))) (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (.fork (leaf 18143082831885) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 99516071190675) (leaf 99516339626131))))) (.fork (.fork (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 87421443301523) (leaf 100615582834835))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 31337759301653) (leaf 31338296188951))) (.fork (.fork (leaf 48932092846103) (leaf 31338296188949)) (.fork (leaf 31337759285257) (leaf 48932092846101))))) (.fork (.fork (.fork (.fork (leaf 48932092911641) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32437673631771) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (leaf 85232590831888008332066826)))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 120407194837147)) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 51129237069845) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (.fork (leaf 52229017165839) (leaf 86441664369572614550765582)) (.fork (leaf 122608365609119) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53330676293663) (leaf 35736342732825)))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (leaf 88521357631633))))) (.fork (.fork (.fork (.fork (leaf 123705863954589) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019452690563))) (.fork (.fork (leaf 98417767637123) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528357404707) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 8412526040113556504708) (leaf 1368103))))) (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 97318121824421) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 128105521160359))) (.fork (.fork (leaf 128104447402121) (leaf 97318121808009)) (.fork (leaf 128104984289445) (leaf 128104447385737))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 129204361715875) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 59926672416811) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964965) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))) (.fork (.fork (leaf 97318390243469) (leaf 130304007577741)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 105015240155307)))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 131404458762415)) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 97318390276241)) (.fork (leaf 8855301943827497320592) (leaf 1466419))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953542169)) (.fork (leaf 94300641405253634983526424) (leaf 94300641436780481776779288))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993)))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 1564735))) (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015642808479) (leaf 140200551833775))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371810785588751483038) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 55531042086981)) (.fork (leaf 55530505150469) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807)))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503843527) (leaf 15503909063))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 57729259987013) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235)))) (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535388921869) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 121509793849485)))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62127843385361)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 8043744303020015894674))) (.fork (.fork (leaf 51133264076821) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 121510599237829)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976533143))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 48934106603545) (leaf 53332287332425)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 53332287234073)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398278219))))) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725718605853))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 53332555702301))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 9298167940976811344076))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364418591) (leaf 123710025195679)) (.fork (leaf 123710025162911) (leaf 9371954918371161129118)))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332689952801) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191888))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 63229100073059) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606435217571) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 128108474179749) (leaf 9003074085041039229124))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 65428391780423)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 62129454227529) (leaf 108807751456828358694338600)) (.fork (leaf 136904835916005) (leaf 128108608659625))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 59930564976683)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 1941613) (leaf 62129722712165))))) (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 139104127639781) (leaf 139104396091565))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 131407411994799))) (.fork (.fork (leaf 9372026984762366017742) (leaf 9372026984762365821102)) (.fork (leaf 1974385) (leaf 62129856946257))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129856716849) (leaf 62129722695729))) (.fork (.fork (leaf 70926084153393) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 9445818464107209818288) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571701))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 2072701)))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))) (.fork (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023743073)) (.fork (leaf 70927023743041) (leaf 70927023611969))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3195149)) (.fork (leaf 3211535) (leaf 3244303)))) (.fork (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3522833) (leaf 3490067))) (.fork (.fork (leaf 3195157) (leaf 3277077)) (.fork (leaf 3408153) (leaf 3424537))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490073) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3359007) (leaf 3440927)))) (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3178789) (leaf 3162407))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3359023))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3375413)))) (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3178809)) (.fork (leaf 3211577) (leaf 3309881))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326265) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))) (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (leaf 3195211)))) (.fork (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3211601) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3424599) (leaf 3539287))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490139) (leaf 3178845)) (.fork (leaf 3342685) (leaf 3318163))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301))) (.fork (.fork (leaf 3211625) (leaf 3309929)) (.fork (leaf 3342697) (leaf 3457387))))) (.fork (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3252619) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327)))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (leaf 1105931))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))))) (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12885426183) (leaf 12886007872)))) (.fork (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10604339230)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 1695755))))) (.fork (.fork (.fork (.fork (leaf 1695883) (leaf 14228217940)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 98965710602256))) (.fork (.fork (leaf 105562780467216) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 125353990062096))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 105563719991326))))) (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 125354929586206))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 98967723868206) (leaf 105564793733166)))) (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 105565196386356) (leaf 13893009460))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336)))) (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))))) (.fork (.fork (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (leaf 16644694136))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 123159530176596) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 125359358771296) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 136354743648356)) (.fork (leaf 138553766936676) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 27] (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [9, 3, 27] (by decide)),(m.upC 11 0 [9, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [51, 63, 23] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 5 1 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),(m.bitC 8 4 (by decide))⟩⟩,⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 18 0 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 27 0 (by decide))⟩,⟨(m.bitC 27 1 (by decide)),(m.bitC 27 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 27 5 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),(m.bitC 42 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 44 4 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 5 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 51 1 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 51 5 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46182978195469,81367350284302,151736094461967,81369497767952,327691245096977,362875617185810,433244361363475,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,59379265671195,332092513292316,340888606314525,94567933251614,94568470122527,367281180872736,376077810765857,393671070552098,19596021795,23354118180,27649085477,55572729895,57720213544,62015180841,53959954474,62015377451,62015639596,62013018157,230917039886383,195734815412272,230919187501105,230921334984754,230917037920307,459649822396468,477242008440885,442056560644150,512430675628087,477242006474808,512426378563641,28725579834,398961164933269543421546556,55572860989,58794086462,63089053759,55033827392,58794152001,63089119298,63089512515,63086891076,34536232497912903700550,204530908565575,178141553659976,169343313154121,239718501879882,459650896138315,486039175204940,521223547293773,486039173369934,21745864784,25503961170,29798928468,21206896726,56109797464,59867893850,64162861148,55570829406,32174977212080062009439,208931102888032,477245766996065,543217001664610,477245765029987,490439904563300,208932176760933,204533593116774,204533591281767,208931637792872,490441517404265,486042931925098,490440978436203,244119770468460,261713567125613,512434432610414,239722258862191,525630184984688,521231599505521,525629646016626,31947657331,33021399156,31410196597,31408623734,33021464695,31947067512,31946543225,31945494650,33020809339,33020285052,33019236477,26576785534,22281818239,66311590016,67385331841,65774129282,65773604995,65772556420,67385397381,66311000198,66310475911,67384742025,67384217738,67383169163,60941766796,60940718221,56645750926,302267762492004626020765839,274909317206160,274909316681873,274909315633298,257312834621587,257308539654292,556419732115605,547622564827286,547622564302999,547622563254424,556418657849497,556418657325210,556418656276635,538822176313500,538822175264925,538817880297630,279307900653727,279307900129440,560817778692257,547623101763746,547623101239459,547623100190884,560817239724197,543220758712486,543216463745191,279309511921832,274910928015529,274910927491242,274910926442667,279308974526636,279308974002349,279308972953774,270508584964271,270504289996976,556420268658866,556420268134579,218839483159155665702949046,379611858025047785011482808,25962752060549764298616001279201465,2416744297419774144179768430778,2416686261896018120986900336827,295005647204103767823323327,3367337155829698736959615799488,311907879299243541086212290,23909610725211147210947,2416152773,4026765511,6174249160,10469216457,36780085451,38390698189,40538181839,44833149137,3490025683,4026896597,7248122071,11543089369,37853958363,38390829277,41612054751,45907022049,129756600832226,116561923903715,116561923379428,129756063437029,129756062912742,402469848453351,398071264547048,398071264022761,402469311058154,402469310533867,391704363136410020340699372,31289353326164871090413,33650536567599693697262,394124871286943072905269487,33945864629959086248176,191337842970865,200133935993074,186939257491699,472847183614196,481643276636405,468448598135030,235322603573495,508035851194616,516831944216825,503637265715450,516831405248763,25962752079892577376412472009822460,25962752060549764262585005237047550,110874169599,86178107648,3179177518985515584926566912257,26714110299565811962115,379619974628471217820340485,257527913381994995692802311,2079954478262363281442927644936,104431063305,111947714826,110337102093,111947911438,102821105935,110876397840,3050432971794649084212494340369,114094936338,29856974723800339790458176694391059,25475964284228668315065503156441366,461828554846805744978694424,473913975381508598435877145,494455678061052546466844955,2297839181240535331792960917788,24339961177120204072243441976840478,23041778044314926414897535674814752,295012731600610359648588066,2060145022143449308805405741347,2139382855178826834701491671332,113021456677,116243075370,301056917940763964056211756,110339068205,2060145021258005580073207730478,5709682305685905030576451060872606052309700911,36750364204313750999345,461828554846805749273661747,278084965896596592349352245,33650536567599694778678,3060342529211794655077981491511,696982702843496172789981111226480280604986,102284235068,2436495720376259463441191375165,28042366043830084112703,229723062631056051436032320,301057360662582140735721796,30550979072081988686151,2535602258997767020459779199305,102284431690,3773395991840173693419877044555,696981374102783336584288512231770890441036,30551231273664879989071,2466273990020326973536880857425,110337495378,3119763651097492908273139454291,696979375635865440794415236090395668844884,83086161844304760700203810415336296791,478750269027835068952154456,484784271504135513069195610,1176138162766888997800771006289238808531294,295004909280271238586569057,301050571450086497807700322,2525627403204806843238224007524,113022505317,27747218134252147839335,37783417958417406103913,2466236504464184582819367489902,470287788290532664729211248,105505984881,20771653705709708188292620749050228,3644777174263631533926868586869,470277161668759962972721526,67797605706495997883648211980384342394,301055294375075096216506749,84567036287,664302963572076130396118206641637491347841,2535602259293131225968621687170,30992789678531565876365894257316228,1881890119114936044387171766661,27009186215327559356806,111948763527,301056475002715806500065673,227301223792641394119971213,3050424501049752422387882791310,111950074255,102284038544,3773381483992414502928971338129,2535602259293131203978389131668,25475964356764217491936660864536982,114095002007,299846219936483630902153625,295012731672674566863458714,2357267556681259363553881133467,1881880445346907620353327534492,2079960525695456527984223687069,696982703330274003277621201394617241899422,165507466301828424719526007485348647327,1733320387077744279796490441121,297430878405763610013012386,3050428136091370625695795515811,2466237713242430244858865783204,3773381483992360453135567819173,2357267556533577324569389633958,2357267557714277038278685790632,25962752021863400147132925269676457,309521760131528172617109933,295011697718145550341771694,26043228021892487421968038046601653,37192671561568915329463,3763492480381408740881655828920,33060294644287072670137,3050406367162458202950262493627,304685908918637764114682301,195869154644657168963539391,25475914766627096899847910121705920,29856974740725743986936139547644353,696982703330798953933988280747377105998278,30830530399284500837764638853992904,250271259014906885795516874,309521759861312195243839948,3179170265135377921183987667405,16877015031739133515244394089550286,301058836456188620449812944,250274653576205597506572755,24989077542822864908519858592584148,3773395991840173693417729036757,70456386216624323759461067773664432601,250275686881884169804550622,309521760131547963826409951,111946928608,372358007887384040822149602,43204940494870398008804077117526118884,2535602259293131199580342620645,18012829986470654568919876942696936,115170382313,37783526090996810486253,2436495720376259463445487063534,461828554846790351815905776,37783526090985535410673,3050356800613450082208637424115,59818018515166774244110451217749119479,116242420216,1938453072505124126963317885601132298506746,479948568225676996370371068,301058541254246842370396671]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 26198039977346393721504458207189678410208814872283580540063393684985390023056925460330597422616119567047571864540983692494516645414893118726117906784821385795508786933151527317272496451303027272218900236246655848635089104611268450833025359242193286191681258828216244747941718048927499139452941993951121749477867411605260448747541857197906865650858089085155630043115266803451063062415868101340603584213470031442593182659797248034707196545669981494494197487862368999193926136904953796713274184319760905855948237648440401996209973763726910272428784045589406021306205406887854540288006305982900714748415379268405550783100179865582970210292454004979964575708381762217345938068918906198789303477913536064440831277083581399365608366362756894228632241673695405459657191952759721173852777857026320586155592775917582710253001986331496493237694053939649536613552939421007510199388595835265429808980652696386271790776893439661521161346302742927395115333086623645478775716903251170753592468512997077271848952108993363525504834517688042590223702468976433239525908070654802974980265363360554575674287111618692171685408938032211439643317164406155227801773267631151816324578122281145113322277202356630628481452656566989512372507273661571558173410474157613432386824799531165203120476531925343647776681660667786977845354864430817440865426902008550090251231500793902978207142961679576672935560265574522561497126700441159534895863986262988741107454958794505219753872162590342410820624014952054675093079860271865267418179892507913206544496158859192237035205450872118338719471719213894415230256123806015430633755141926649866822065895765798983783035726492512746476583892299746894174657531221466599501890534763540899206540038704076895085204862936965130025286263701733724528540413403081255691607014850777555761104543313528956247834816942166176744122078326399662413365244804910669930888763045830033617090182021363552746106689151949662109498006490567505101302172598177746660154461161903897154301929671763939388795013762448057682430509050769769624815728149247594556366539637519042014253035611160423181738569425300336493802527347180682881806597993843093580085347419027450705810316029393934704775497409762377263456637676009745801789296416293390841041353882341189946708238732858405314037995575519973171755939565499113730901181604507707244669951650598388019683424072189580443132821507259800336187311196103057080422102019728886035300175355119248498259631369726616872104689173849476224871716509144236575525150494980992723354479982908410863786631771842129765263568497874785727197946271113704691378503142161121294714002153587603944564073382001712459429093942793639351834769688766764556719573860855729903251722754411502698370547120950096464132741182506710887789788205999297970456383286476115593255152108488037277256536188857428877272732556517616970283478959096559449410663822227162193128168372823358884823152725338214886827242492627900288356477135622688385762635085666824882394982623359033975245647470250656474180688689107933733485056619600842309451655888414008592150620635080816156384530698967268134698273442996950890011588484012052753331050673624907148975120211397562772578326834497532405882883675172894216135742433299893600920806895990417284561343656073650686256717531709063688123423260207382707574308850189327241808753045214672282018454039674244555114571095768505932040492473277706470610158499455947980996505011190905258244168517141812292733778533956683714091332775990948288692910174246605595411892274006704317163946525333272739419111365208964456478478107335754565258291214981721574408398695722347264391692253550654777464629940820695763218426397499683523358391844322943712824937584740264746281444626410758706583665539921886139115230992166322886789359357221881592608836068706308509044248362684709563212616448451235256219542657406967220731067406583581855442751793464749944582775842289900097829414115943783799702231532292465576681615016853946269774130905891836607274971289579819103471836535082536587624713326256596611488310891172668325606330799603127558436274776617655776378861038729583007152076621295034908281933948767477279473932054426828173436121112458369949932770344642785975676075406248504748069360215715819029392050233954578847248135132656334572180109018377939700144453234303779803851439877256118274)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297423793991242607867564551,479958604479581744309408274,70457359891139638563532955323616924181,110873776662,696975387951878086046353748768250269405721,2535567194687464794944469766685,115168023070,696982703006230821012279327862065770959393,116242682402,25475914766627096899847914417197603,25475964356764217491943257934303780,30830530399284500837764638853992997,3119741889989765757008772010536,4248764971648702732978275488297,3783299521304960605267365433899,114097164845,696981374102783355927101626065835537732142,4129908222390964493305439719984,195868859424670205243167284,276871759909884336914338358,276870283918123871910335031,116242879033,3763492480676610742045980365370,99063009851,297422908529501671078990396,2436495720376259463445486867008,115169989194,84567298635,3109858921119466429900986946124,680641837828544599656069614922436250604109,25962752021863695313052498836361806,6277859094679567404317006829300132622554195202844891320921,301050571432061101766021794,64282597970344023908634002757009462418500968913416407876276937,1742383309311372746164422567164987764904667,102821303054,696979375635865440794415236090395400508176,2060125676673734074760981287745,3783299521305122770042350048069,2080014525801965732134944946546010033034054,19797682029174297879312342805287772,3109780340941191465814249509726,25962752021863695313034906650448735,3763492480381300654490599134048,2050260844347294320652125508450,25962752096817538850997489246409572,111947453304,3179160593728676871368181158778,754350790294171393932797515581561048818428219269485479,250274653576205598311682987,3763492480381408776077034001324,30551267089131142353837,36749337333016075899824,3109852885197285618142229107633,421297580759012034748111405192679787960982600640315555478200816565,28272343706908841975517695773541833441674429250191042207343199987015521246,30551267234284932994015,305885979580639835958940640,2727360564683929792699705450282830074955593912203563349499340039580184827316966376,421299188310099408876765978727612047175133050019014220635834848234,447626658649992037083567973190873402370803297797191705795783693297,4071292604754137375545264402579412208523366881164890960002160209204222,221259843357396374617461759]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2749643545859653438797871359575576294376330256198594064496407842829357135183628509751031330589052186859542229863013090267345966980632413442837619290677024450168437134774177854685454930307787040717295705332389656982925782166086861226461758553923757365086282003737332937169637485998380596787423165269286824586883153697981939710684972754375528118496971943565262888939493246448201068899077450322547355395524376290162591099081503602285409609462655245919834400052009586896406744348079035521359535964091445185813091966172905109909744207305875516770884876643604949244636674802382197297741362595935749672815561790027018203007592601371705943270503735702719065369734580699847810817066076043513888061415381602358950455901800743081828926920286375529136737365298518202109059243502810426214675762193286665185340062320021077648816104708764200603017141297496836590715700740674497482088207174536036922869070370200438539688114580577564711139660232825574089176831530534908403232261572920538683988181537215168012224987628844451869216092424587280398613033265929584157311751937109063656675961104968668057763342508662870817157127079504183237268996043048736228640019127362018036576867829639258633972276111174842092671755486692580136915619392680053655821177423360292272760810779972943603713733695377064901860940949404584209563226188854720695496644929206644116918970608670241280662226773393898136541050981963165450152153549783726163204264700355485351551485025850292096974559780467633606963214717078040446532239395268302199273749906961743184488201066438084931263889240741722590988790773407329997939144143045136100240835584768417203610863357527768220204998485574168916201943956095336895641141853426538295351126112513742760150822036438217043641096326214534232933147020614823904986452153441887073104263683970973811086329981893620783218173064191783659290427718423163546696062493368447552664867344809128712147195798430314598091377539752065499998355198629423744460766621965023879623024219040293671217102654788458418911273588276040776351923149369457328089408361082752435886914424863198298737236133027673675321774738172424729837763517116094593637327963309763215921244876495538853484201913403790668921272267516792895704689727691406240386777223417070255535052544815681948862577524107855642573345025229023137622694676562821510409103669433112065619061250094625324778147210704299780064129236027210803877741329634290844031652125632861569942194670044769173309239532946258554030831258835873729371416204710475688225939523905450861429542702675976833810904343233457500134594528009538567411705445837155088181469969022421529794397017375102882943291054343132420850821397158663677528446907015608700750139383106938537551347075336188873831632826120153518353853072000652140842012410047738667089029312280371156764022456009367237656017176961297843542882816334402464044349894938158151198718200666499230497391043939172655397945059296281114311866468256557186367294882516050022292074928810729423396117985418862056263536650035207953649757711495086642802044288209816814289835662308300849256738221490225751626840193025651166705228883194329428847098523209671250560930)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3729382960772813826,3356901745139460175961462977004424805539101647376689694992637000848482,114094019708,309522350517430315079472321,113020540100,86176994501,110873253119,421290750904513030879463176090079213617132029009119190741933266229,28558900526089675536221329599468857,318456518042910542967330644285879238798190720695342561525732300104510082684230,241814238730091270764696931,24339961177119318538449306784011621,340658012992942025466806990818814702774025927339197497544773506447,2080014525801965717620751525415156205393298,2535602258997712979467032630675,2268127411667032521142139196820,461828554846790343225611672,1897324868788201331593182095699580247073050393901439958761867602763998560878138795,3451263199559597303833456449883799996579521232380353544343045813835244,3451213831409770748964562695341852094441515846214196772931701369476597,1822468994867658184605565195766,9233553944703754911959621508687082288684897785,1127137501930313440496548960580148606539263]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 68457310244242950535840112311621250872681869646160346368032133797290011370636194334132156299320316075373408637341847287358777698647217810371371968689236613982802104075880080778864212155335156202149797468414249095541512908921020615457451858485464975684942786082969863234977883219201511496645745218097605617689332919413813489727458964640779366053293490551448944165245727715611552387299593728391762860691924521838773850614577712919677695615309609023333577042160481765248799484012002592702390675813839225944551007754874162280657887842994284481681361733406788349853937747914654443164885509088133837237427700089360251436397806278313250200518636722824037571587665846181929067752149771038875289222885416086275062187903335292869601019815946649771814895786387175655979081752293671354820909467567115438894489999188153937893935805884963358318663343248746401161844975695539014963071668272454016976316409617746037442860637136826814066492255778495679001720192162546265353958371547940693935744575097377300502774429750781145527818627524645750834949345149652474331818577215718958759535905871310488909722766023403686519478470514564209693161432683623762477041063453788603087236531189595418886036016512749893070598234533201317094558179000751620032339508266673669108951348866393427904881477181059745305494762683866334300689058426228440590195062236347750702026753589707252328169678599026512424655726690359178129448972936218505744827770603101439540553147693491249791417141101816572515849446814907684871478831576255585935153878183609976630382565927819654546952289724981617217943982199724935262756450523996933130654260791154149613960666996908616834131253147591818649478790733361751278519444296817079066226386708616536618001318054605936477888927578976890039555106093164842694894748582286665289080386746532065839126660733310685760292223428760638929859159032170622306523828720794560845159777049506978067647772711118912102038925826476676392295443715029800314382325941309656834507652201433430854306614567004949733307562847773765902914870669393082344889495530087102996451762246425137268807153967175542551570684562187045068369187266171041722527532148550269319881041845504058363266572628616985750880139719187598990288466071219526814115830254307254931839661641116725254208991703968423838661517615403282541058286063277357945980636906896546407727243081427147085367337881833448641026838030715533212754169372724309529985776187176404236780980529995733016055091804540271537248527670684847571161698256414226307467675225262150580806792319847272385099173856834317426839829583465927563163161475283915386045389778229256679186564181763678269064593817922810206770387022690524338651349052116981764752329578014816756171629401568887298835573815635271469337200484907425476142844960073898764601530880844506728595321599594212122550083730716803642976869316313068962596859031874656813996)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856974723799011120428926998320740,24583548243775866126092999677253230,2079890907517089378343607778487484632438527,372366714822651027402135297,372367305118461386107787010,2466199027616526871086307972877,51427093616273563339778217078047404894190407135410304444536690,67797605706496000835523644320311875447,309522350535497500080347000,34831632655246777522042,25475944477188039748974511996180347,3050424501049698372594478258045,231611678119362174938540003530413373095176671953282419558878450170619697043328,111949289345,2466271563903663596975080740738,285340734711801393967175556,696981374102783355927101626065837685217158,680645824944624516937202231289189549873039,489630011036498777707059091,10304464406751048211630740917884822,32470161148251430590360,2228553225847625515833628432282,696973397761173752458366480077895551162269,29856974723800339718409370964760478,3654553748068777187027413112735,379620269776376397172643744,37192743583977506772900,275668146031837441188992934,3783299521304906568672933287847,85080896283817780883480220993607145384,5709671402691565407028321741493552573827749804,116241962925,114096773038,2436495720376259463439580764079,23909826915584906827697,28337117550869238257587,33649779844097590302645,36601258895891119216567,23909718829193849739193,696982702356688631741398027796764844824506,34684040540910610683836,33059484033738884519870,23909772878986988361663,32321614270791040505793,232139437269527187454072770,30830530399283615339889356766091203,696970071039894946381681397786508253992900,25962752079892577412450068075026373,2436488466673677744489534003142,37191554706249824999368,34240472037204135483338,102822352844,3793203037191682791817545258957,3763492480676610709047746140110,32026394321216353146832,25962752021863695313034906650318801,30830530399283172113628429471356882,459410703171527897864083412,2416724952245188739340851320792,231611678132828984235656753779043640989690870994250490858219230622208505419737,28272707708975181022729340208872874680429844159150920285663282914775013338,231612230191666765729298485955505777325654881876787937862775014835173264201691,231612230407372670354228601389695686752662814060491284140551070338633040140252,231612230407372670353296832127496928639886929663941916175726659060774393354205,28272909956294013345820645938842362640776565982378509915107032676523317214,28272653782499025023142797211085052929892599765076212213760326701721851871,231611678173288654710248275357796155099320655271906333293485351679308021897184,231609579826693324549556930123757290831595497076461581370730205768217609377761,15543196607723058113220751614272078477864124088503353007506196049493991986220716267490,1897362868810328474442043954812541964561578372981443619366688913444913620479907811,28272802093473093082342035913594644440112561398596931489186110062663571430,231611678132828988453967205660915988395855259512745498514011515776443318802408,3763492480381408751883483224042,20203716526246517828588604154877931,32174472690159508330476,34535655966783267248109,34535655962384952006638,31583672463447323908079,29517529023204852635632,30108185121534821668849,36750039967126250625010,285340291935891636538873844,340930363327552033328273397,319167042423477278177630198,324003335781555780356020215,355439244482730615270086648,2505817944724565500779637282809,406213243949297436000262138,3109858921119466429905282439163,297422908529495076428683260,308303240906033340366493693,279289906697023172663089150,30830530399284500783604893213956095]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4128190811702692526311257950080831108236374307723304800090832231302590046717158330659185598782184173598210873578605762572039909589876381111023334824492619238154794493686789159924957962714490568733299499965390429685045976475917000538252719472676981388368343547063194204706807482390260850669716230805325528534737419041968404971198485764050777850115101576162462000851857697321704900353980834523303553693653591106324150399944367221233720939840884717780453287184804122391057164888018409704669077719553228853267441676497700850313947250377504233573899857899067041286575401644940536414644354105683422393902501217995224907008970522533978832746879966160111802614023143701749627039707057703224251547641855162086094064636949926208082983325302262238236975444280959225722178746869383307049432446286727220776508580587305058708550619547783589543091479322936237684305655632430675573506621209496304497743102165503431937909160874762817249039795315836684177662013727424512093217668046604552276131579232914712997919644871831938410632054403964393526465981506608033476417840631956883114992354011245571069590749090245326115064783593156542554905229106706913088079552145012638104696210377470549819615505483494623038814393545161059153274656286639103955455607423278740495476360494721292851183737082882289292683964008906627572385260748063305634866621175816111127519883035164376011007422691567630271983412602122348341774324913708473027151103570670834617309119985124487876929847651764146128490774218547306006206501624612349037729279626651016114647569740058174728077972545320313511388677355582165386977250853782957383634421195050366299817048141892195010727046602927707216730124509418808628336996195059431765915279967581037994495430178096954540166076998779623694405604975654955399425914645729159209880482450235753434419837559616172332510767120942232202319545865910268696613034134046339438346990697629257113242680615565404717711763533144086720631523109480570732824576796670809282115733440161179132135616288880472743239905238783071256158360538281630591080401567246364720234166871811754047758820131498441500431394616876934300748265444379667669014088026889624218384245731423707368797395749122021312227413382187625100543988394021460836559719174793100411533263860874872258956084277449812483137032835995823878615344839629328118667866409343039299926678425965781649571883807856537400076192782979761068235902287797106339842041174534425765751956690701484994285137423942688608605282694202645825321329249003973418858878652907938965341022005140739693657654008927562057426238058926032421446623788225920220307118629085881141504110830511229708485282178706900923465986411132179989952949490474364331244063119604286220679638381474129094937173778599543862442222354074577482744881656422551394179274023960463750693532484165311534179288993684211564970797458235902064336179043320602443614952666158935747855739392756829814029585974665777793801020188362428871132432039488703427273536184777997084613861912966536832040355592972643153357876403114145056902217303490095049893988993876699143290307643136760752471276743399542821062245570690431277278191170993015087052693644086364928988351063779425467575031265406246290740909)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [493256788495342665231177728,493257378863210619048630273,4278463442890525758129441544194,115167762437,115168221190,4248709354123799555275068381192,4248735956100614165207198210058,4248757717651027156438692468748,113023031309,4169524719433412293938318612495,105504217105,475112864947218479671547923,475123491568991181428037653,489619974782594029768022039,109799381016,109800364057,28272707708975181022729340208872874680430574325896651745798545015821309979,28272707708975181022729340208872874680429438510958847252254803969749293084,28272707708975181022729340208872874684419069609635545431326924086713784349,28272707708975181022729340208872874680430087548066164105708370281790445598,28272707708975181022729340208872874680430249807342993319071761859800733727,28272707708975181022729340208872885577442495067021123878025783084137584672,28272707708975181022729340208872874680428951663795247110008498998116325409,231610021551924682938198754991086589382090587947734833391263940287258822449190,30255578934535570724903,34682797512225863112744,4863988760683452459,4863953572553267246,4863988756925356081,3451189148037892859904372550861376204211527861796843028359186060941364,3451189148037892859904372550855923046358820244428255159894385947318327,37783417951811477477433,32470161148247404025915,2416677798529620899475105159230,295012731564541987458783295,897986070980790432665326748704344868022670013302511685,231605383173950818781893590522550680194935430677910185405808303116664085682249,1733320387077744306186111588427,231607591786704976708543937600850990279323977680911154718127381253629416839248,2416735833167861145145346496593,1897345678823830059997338266205061533876034869937869345049006289632620412813973586,34240472021809630517332,30911630250966687422592375340832854,20447046011897116604632826269276248,127328955799135007014825763181403329567411170138631066838442257187047476613937723706185817,167502525477800362327216208234809530461,15543085440985231427156775671665926063977852115276971927467061727791627431186707781727,85080896313483610685307660605618067555,27156778182317086840933,2436525944407211570107343935590,2416739461273719729718365952103,388084079814264776556419176,2436488466673677744489534298217,34978377824552296487018,85080896313483610685307660605617281133,85080896313483610685307660606423373936,28337333651061303842929,166173297343346817027320409715485775986,696981374102783355927101626065837685741683,277154422952952319775224271699651991671,279811905220486822755186768686405523577,284123838835811646958573692,85080896432375420563080490960859601022,30830530399283615123716574652307584,29856974723800044570495395517995137,85080734083966908521169726188792748164,279289906678997778231400582,28272141500726418308354582523020625714273938364572986065798873966196299916,37191933081186291554446,37783490024808610928786,309522350535433726526888083,305890702469599640033040532,3109858921414632362678089488534,3050424501049698372588841572504,2268127411667122595333709863065,960849642022646730094657459984332922870753053791951022,28272694247104406250498033076914419631360464830088297864361866194828138672,4107742508908419249,2436553755900015493231129434290,295011108088942715088804020,2297837972314715717163786213557,2228552016921805903403476981943,2228535091960079097015898347706,2238416850724183394544560216251,28337495925805704812733,256320610695527928066382015,2297896001934901052658784934080,295012731672674566862411969,32911838036754411624642,2337507670653596706381431478468,3451279653199099727167261508470956244181362374085477165017318477273289,27009258248725089687758,1897360153718489123586521636208507286874065754593178623648319742219453005854677202,2357267556533577324573147830483,295010370201167567220512981,276876482834883922386098394,3109856503562993133419739551963,2228552017806835285577062619356,27156489905753658497247,3060342529211758617482721499361,696982703574168047623575859793126546118883,295009779833293012843763940,2268172147088005049414071228648,259947093583189105867266282,276876482852898333780482283,29856974740725743986936139279145196,24339961226686310250395827815454958,3050424501049752422387882268911,18599518478278113868041264508337605878123763960,15543070612357932131181786796195877162673905845569261018785107291107370825894017112315,301058541308287839143500029,229723062631075845329590526,301050571432054504695732479,305895130084535885419649281,231605383173950818782040710094473805525337831992516615087435702085587851024642,2436487257009826217531498338564,461828407020607583086942469,30830530401702795144691920592607494,3050424501049698372593137064200,231611678321561774942169801990415986247823902005561002727932743778896773912845,3050424501049698372587767830798,1065681701128784267321395332142932783121537472054204697,388084079850297963568535834,696981373615975756849193685345395262069020,3423140386208717088,309521759915285021760067874,15543196624007756508544496458098650100274948828434631951591739174327558206100094589224,85080571794990405781694210867874371885,231609579934539693236388774126593971056404249173030090004355030012085444811054,309521759573011450078992687,17525824341162468728607610947967282,261155133526676654541412660,231611678173268904236382713471044163620220317004706207492030089343863920793909,23204334450932379557535878146890039,493260478438632557954406713,2227012519653604516969650643044061765900603,15543196623104787459715042541351095147112960098506321467423081147611684043890994977084,309521760167585557207357757,231611678362001694942895761682416508878353348016016719361743602500552189286720,35273525729731649313089,85080895838114635599865756829499791683,301058836456188616423283012,3763491271455481086040912337222,631635859755516942799583184777927449516361,3050435381382074904257051629898,25962752060549764298615998326020428,231605383173950818781770969925366970060799434411178536768125458245467063458126,2416735833167915194939288623440,20528215254729396253992505972136273,2535602259293131206177143953746,309521760131583148199024980,3050406367162404153156858976597,15543196623104787486683216731288340971624750135903581401774500224475987274255140395351,3050387024349290319090063022424,3050387024349290319090063153498,2535602259293131225964594633051,309521760131563356989200733,36306507388855183972703,28558890586300848794977315641629024,15543085437365624359075157672689783317439425715433962787223279758033751622479762430306,231611678321507472488260134217545319647437485709342747458489853439344072989034,28272909951355892637727066799227804617116050361651745105786035890021472619,2466271568626570575564973414764,302264220284781517201021293,231611678119362174938540003530047373199641514461471780533874013020563489167727,25962742176372263129407868882033009,231611678321561774942169801990049986352288744513750363702928306628840566036851,231611678321561774942169801990049986352288743945773561694082354776853162760568,5665004573425161177170812983153790784528587134,188755243625473333767035448267299756415,1897362869031346117219344899849222154244965305243920929342676526645001017302980994,28272909951362521355245337156988523724643080600563184202561864314087807364,2228552017807249618943145875845,33060024428309432015242,25680714304861597833612,29856974740725743968868964479965582,362686601186334227162306960,28272909933259761684901214581654992518635255947174621651476034477104568722,231611677903659564537532388288121082934928666165304866851430563053647726647702,28272909900345251360769679492423759957838184707186933271145060126214592923,2436525943521749829172438276508,1897362867926864447830397154390430072168896399883393906107301543293741551045581216,2139382855178772791505962834338,615300976753017211059428764651775691266468,281713809660911340265544101,4413800345921788330,2228552016921805903403476588972,295005647204103770776639917,1897334819670870168393052416716093594613951652506663676092071968997376785309243823,1897362868810328454695989266958069458701948182293237559573858525841955260296599986,16414045439516299805913073099222574590314289591,227304768017763046341253561,37783490022612004641212,2436545286334863663240038783421,24501794604991983818438259325311423,15543159554255606748026281142204656377903133847146420210237600032577827160218494310848,478752777568851908727478722,223678285904993688700590531,3644650234838800546445638769093,40641149253296855611444515388341057109246990179180520415847362124650256848,15543085443699550459582115268768705104163788924883804789957958943800811047303182031314,299836036667092439093909971,2268149173217337386396398393812,243021246520722781740603862,34481304688683962324103680413309399,2080014525801965735761722369358898293807577,3783299521305122776650427079131,4209140012420629508509377403359,205375867702510262222590531748359707108,1897354721436207832114342053570552020086781329974087042465034802560445891229260272,227305210955804592599898610,15416473566350498960768513977293301,247857539806734889492552183,5709682301696517132684382637595283649372756477,37192960029470452226559]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2341822337363014048786672778610290499657406134252571830286536459514857519956102288210994156516936554246135197214993330661178147234956015413167127308807556603193069837474448670439894929126980201974264705950598487999372950988094314851328339047437397904825591504653543735656644453001462790697136717842582094936406775970998758412958592074424033055462313145035700155071454305845521652201005534936747720345409899470156644937359286039644849870025087706841626335276872059221890507974939212959788532504851487808925343687957384541134963257115032819886947280813985690723581834410947940099976854971849622310247480431196489877806643384293252706616051762076391515259500019633709129672000026718699644648840691328703812402207335169311839230496886342244680336915251206655018339564115741093954828549348232047318317926671921514622383722407740311453260808992170900018879090972149207046264665673715212915071060713718649723554678856615932361111386078247726041893936934302636941646311227349066749793945775129283159791607786270573128650266550217959013104294044016375378313196391007292262896652693399982294301749041210710767485257718600363149063854281306516329833597839512945252261865700453734257599934629301067582670547860273002710901557186663118702050403743347031469031518084312154049420902568756879998341721478731792302354411064386859022559421319184584568724676178130487969862244963797140462794949907050072201033572823116801429271158025783514948701366804784948580852981030508159369703554982319628343836999122759284407212737817330315383822878179247667768220856616779173510569645972826675626423296987639575883620122792433478662618478898387801704797231479989396590289465457421840624845061432339144889489448043934961305055851455833939045542399510582876101659441713174270551174969708897806886703749242216006525338945694219333219022030810122895128301271794100249598386865227601572939071064890423894036227072654828790956675200049484044523014966347407252499589718340321561560535528270958185872384983935384727602524335185264897655388083176436514350997854553491662998338294887519004782820003564193269054202246243830023583422297256218002532666556185379530062216735670631266942242887655537451679468105760352527848045915024771695308218611852423133964316498072922457567683333630020132744709838948347674604127367611348866311182387957574581173786071027233078062081528833262165272441488045078114917900771459107298561076532229069325433212726076079581384201058690744999153740082112636380321816508277834944184373124550088209541827904955055213510713262289978948600464821549550647361188207783594931634276501390586293527568804698478573319372103730139565352146740364752353514301044250414936447904698836302109409602144428706143450375001053583443893922573560694234038387782474866678673619658267906763538685134063809247540970145392308869421521422267071104962464062200164092930912844565735446933224402919948880356248029169360896160235505132026376657047147629983568814929947282945364288686510080099219099265384684511136544839576842641761918691902912180134510080003651813082015026719749150132530318090955613212036862015323924042280300918953262078106762547247209374996516794634441618238168813701652706981366182761883249636575690148287895195394109652464451058408949861934451728919483119855389978818810436917892141797257496711105987898346209740516726580820215428569468790514601405814456940787270560094974436645900909850766843205421633274279231433566392390515772892489233777825057252786343987900063893958704665836922555773876564647722449852617446535466730505399916416426654216415094128907990366366694161169280738434366825379115715405555019737630254062861167957244432401157155011742975309431109604141418504622207696234270514442152509274945022278266566003077268892246086492628445949319340350653374)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3050406367162404153155515980288,83084944741267384262372136243547478536,37192671700111676971531,299846662153929443692812812,304685908918776304997505550,304685908342177013692111376,3451189148037892859906199427902578698340456593227704027579127002569234,29518339688731844581909,33649113238778796218902,37783417916627104864791,37783417958408547637784,37340443892473248225817,231605383173950818781770969925366568620163271506286912048126581980418498894362,3763492480381030368143943834139,276876482798848542256011804,295004614078322860752017949,297430878387744801109088798,276871021877967608932833823,3763491271455426926295272299040,3763491271455210764510153841185,3763492480381156468933510470179,259946208121428378947197479,513811036672437910421019176,279289021235282238562310697,10385831779219303918541490603072042,3525804362518949643505245526573,2990941722028486155076035451439,10385752507535460148077245159086642,231610683769068338881120744294091945041002341900511844870915898184400354155059,10304553583165017636569135665093172,1897347486860099137107151708520004536459217022164216363624060702680473977677421109,231612008904366922669367895842774721583764983980049743093540420690130449996347,85080896363065285472934564519535352380,2270449032992933756500091496311779233274429,59819560017913150879960194246011722304,117291216067192362033103259118331719844494982715969,128617809089700860333219428829049656055407378111046,4961077789709088819756410569849516814822457746616255908024007530781255,9317956058758073430759218042018397655946250032988809206350,20203716508109826863525316784855631,696954784917923607973549119310533940386384,85075865770822369042751486915555170939,4129921523083899487665413069467,3179184782133857213492353768092,691534862065506381993547226121776928299678,309521759915375181981063839,2080014525801965732132583763304575209904800,3109858921414632362678088964769,461828554846755163417287330,15543196594151022331202407641427566615117739406282072920247176578912179668812706355875,231609027349945109145811741991560180550961357187863376695529199215155576838820,430393531643407235837729446,3109858921857354220447924034216,1350389322679107626046644106750268573063857,2436487257009934310518014188211,296213834703536110908840629,2535607095586795531661597350582,28272694227353932384936146324922994978860740175539530608433162367289006775,253901135869125508853242554,3783299521305050719057461844668,37340209683300512242366,299840169314346650763565759,30830500677841897104142951433804480,3763492480381246611295070231233,3763488851832612105955277445826,276871169560024181851691715,2505885649293406934004113480388,309522645737445878182714054,25962752096817538851017276697385671,3050424501049752422387882269384,299841940706251268654144201,23319278795876943829707,299846662153944838734650060,5709682301696517132684382194459074923416296144,3179184777706134175465432160977,22433835009961551174355,28337333750038288898774,270825949751560991858006744,23319422911065019685594,15542892735806656537110815718672896960624791472568407169582589065405277696300374301403,24339961183164980852353369560455907,46773628005604124896129375003566685446248291572454,28272909933260364286667811703008320754421263087003615791187531437505256167,231611678348552986195909544699883945749312123717996672180233943105817095183081,1897362866380698026495974386849377694252768868263125952074689269201806121699121903,84416120086088964778120943507185507087,28272909925027819720587770124748297678917342383112794989243447850032175940,696981374102783361971730724138983559174982,696982703574168062131423673033407901735752,231611678173227765818931612348605681669576880469020403186823733194838204750665,297422760703314519340653387,231611678321542028887481947517910126617633213799501209897545140820536590605135,2466199027616472814692344634192,17526131376891973987564163433012054,28272909925027819720587770125015971975453146594579207742700927447169506237,1822452069906255648387078724549,573442739786562879940067493432531687235873552937623286397395235883370917532803744067125260053852560563188,231611678105827899151055012861938054585690868802459979075181916733959113055231]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 372929884885367145762464254098580436028899439245340049281657150127574457353675655529690242913924562699632414066115644111624295886407920623913521898638604864581253673596670339480968232410488673512216034131918332016020398466016854132276235374564163053467084893163959991210594412236589828343024434064861718097228060193268536060430492662145708094374771606897495282288019555699893832496317289472912775825167613781457418750365106226418922379166593573066913908019901830391141612848150647441784580688727873988999193099845285450781824561198495887697561217240486800968180893341454426896953919073708156578568950167272212104075584655919892103290571365019691425855723929385748918836384478712607919661022605720433771812324972808864181216852761126371203161050137051075687766350342685176439100343163404005348657482967675520499417846626625061913508876521872937974202870775018460678883612907891012842470411277937044800350995074177535907637308168446243486524968072167714927927163820629582392088108514653815922249600106371087583301380747732754132114852470699119975750158548518602802057835030393782846428706556489838527592864671132861777277803750804646780433551253899116482100425907722427235034379221453638069983651033452654762136331504146551951903998272166164327078191089678036950393901398185633793116809939947503790028658906246570545274000283887221449355074456113577745247548813550175216402922580715974898258648742012362450774279476788605774477255388327200577286577172288556276553100445488104750702008699882920510311165912321079634608055073635916641568031418989796590308511538062758603996708234630758350963260976171168635686809308529204346317890893142224695928829839351572641265829967325271353398064628948044158838850317232842913145297129798056149862609239403832100183745130507771234309172963546792971705618059910567183224093403060704866945476073428272499773943107739278399974466737462766928151360431849198339892053647716836485063294508666179337039598801614891032230688652538071422844915429553906288137892496058019537866511288818200269026558346752182543647363291600142206619279899870947777146457566115848480924071378886169121499171083073239317220066709327459031550854113392540407747871103589136823364839886853700780346779090940948808898595674441421479132494218852259847168776267507004273997216434001522330694570304986729636754440835345002535835949074293224175388966129914705664715361839228098336135491797915556098465942182938942752091099583749443775455618506928622805726246149967345313460657304533565921677470022257895567009906417193920731122638996819628446262889082170590280677784510670905184811085269545150364216496221837617029254120885747550334002365688724810208761546645963881757570609133040279750557290942793880151941304983322207880876629293199664067078789756525347586650388918660514040872758042144727300149314979904365503971276024673169459535286937323973964650027299276607964550875862119499146597802929413624545880542892091797664709780266532024172866920753598610945394685251769117406451451159117265979864051188084443203242992297370448876547476575021696554394537406498154767600714628531951980207625219642055358853074793486736574265412589775446577829551226717281190554420660222878936568657148128701264074892316216008194270512843769620481930)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3451282949832497524485811782806188681508464646376072958564832694770698,10385851605610567035968202602880012,279289021235262444668558350,4238861446611476676781947231250,3842681952546502449131768650771,85080895838114635599865763428180499481,309522350535444721643166747,276871169560024183193869348,51426725805370403228738086498201238567882144421688598468074567,461828554846766162560097357,17039707665120274088873382851348301961787219022,18601070166536049604659561728075665039814696016,1747775317402283200554601264791981019765842,86176734291,2535607095586795531653274836052,3783299521305032669462499662933,1897362863067482330909131709954550128056241496306097379020104987654188560899382359,29856974723799454220641849069542489,3109815400085126236027799542878,3109815400085126236027799641183,1812555803146926324958976580704,3783299521305122741461758975074,4159633291181590822587773492324,2139420334093258508216234679397,34805823222997214465552374582713447,295010370147117773816503401,127327620125339658568145655778159050289070062826941487122908831314765132659764533427051628,127326405927637433059856487995781626674557191980352817625392066003547803868902287760039024,355546171127948107679741111559261094446499895497567552451927630153928549735537,362783176705280369893714298122304088687329269539170087704393729154423120338034,366401679493946501000700891403825585807743956559971355330626778654670405639283,369115556585446099330940836364966708648054975557842722151816876134847875390580,358260048219447706009981056520402217286810914495438919273117727634106019486837,351927668339281976572754518277739597326085212209036700927209891008673270209654,355546171127948107679741111559261094446499899229837968553442940508920555510903,370020182282612632107687484685347082928158643580772622956859828154917690940536,359164673916614238786727704840782591566914582518368820078160679654175835036793,1307904423212667704817401988446816762060648223318476073102673231577115892021603763006925380730,203423903777001708244864046773170562909718498233804975964837416676250993112997877166316667,127326405927637433059856487995781626674558653660396112775011246390498012140722956301114492,824300440190805030897181760847922405915220802216449343151480733052026186333700240685812504882314156842109,1434200653745405842166045621128198007006908307795014837901858262296904641783047249812714101886,127326405927637433059856487995781626674558654195679338401795502780871795269253548453600383,43732916042413050050046515688525661291888320431325419551169117061010168960,295009779797226828402891906,127326405927637433059856487995781626674560480537486333877151079883312576368302271269903492,56375556011562765327493,15543085413843147431259999134426887623495267490270077634222679188902170618467059244166,28558900489821458171881489800273036,2416686261453242200233012403348,2228553225847157128277437029526,15542774161088553840314512694797561849921933659361124740863168931068429728059383553176,231611678173227765818931612348605592444818014863587775382294667725759015296156,2466273990020326920764349258909,127326405927637433059856487995781700255299260858985692917927688205990495833803260084559006,19960198792695831695346800077249695,2466271563903627561578576092320,2942277008724903844140873358055690990116164259990477453314500316821415676287851684,162184315222353895374032518914072779941,3549170796561996967,231611678321561774942169801990049986363180440252675094243029053900768807230642,231611678321561774942169801990050254026569330880017285400087893460406093749429,28272990839433862071625866470713075531375622664576645059621600033194122426,266892852805627895558569576161984414996340063487936495609217917397870059855035,1897361958441785164376354963306229747681819816558806790816065700597019765189287101,31436566948994058132673,1043086268305079855617458361247588621089750777019648547922906643501212443261821158795068579019,28558900509164714169720502517013709,127326405927637433059856487995781626674550614063242614452922997295831989274696395088075983,696981374102595161235836397127579852610769,25962752060549764262578406019603667,304685907207250112625548500,3763492480381408787072150281429,304675872592813963555413207,256037344439629502237609796317419923635096006157803108832034079252120209726680,3525789856442185970490910317785,30830530399284500387288126004829405,36749301304219057396958,3050424501049752415786249100511,231611678213728570291796527635550545919054736313821524573399266890349217586402,30992789678531565876379096182627560,15542774161088553840332615656193469768755222025329801994489247905456956711441167293674,1043086267455177014942346757771412763855185160758427451289995459896827576508679946837756746993,4107749086650342645,231605383173950818781770978906659996071516039085109845195505302095821538598134,4107678717906164984,28272869425868851412996687493094054755857955964780627804373858425834315002,31436548886215157980417,1862084288445315304944275397893,272039745962226158515559688,297422760919513692418055444,2456294297195670428757219089685,2228552017807249618943146269974,3451282942601227285463047834489233991119117505157288665214750760901911,301053965632928879660014874,231606266651406392920296750128090897762654280960049698552387507372884829150491,231611678159810322462052569252258670676083747224452410847013039641535647587613,35126762546024131370270,31731696813386354171167,309522350517430324744297760,305885979562621032960138529,305890112173789270858407202,301049538270257989645081891,301054999191141112865398052,221258367852090647583956261,259946060457416992473521446,1257880076069948437562737532199,231609800642101945447650352048232572910315987407741972532207858342923013987624,1897325773413898503065285121908312617085297191177672238344821975423874940791954729,231605383173950818782016190163991959116226727212821310618174439538168485911850,3169280050826692272139925953835,85080490189922562566457277885816675629,85080896432375420563026447766136462638,7302192384999163925776390898785583,84416120086088958432477013146604674352,83086648701388798739528118722262113585,85080895838114635599865763423616671026,127326405927637433059856487995982665605514584945000194271063091599469615401041246881520949,257528946796050270118878518,253908023169185266345754480522927447351,83086648671663730686843616574586756408,83086648671663730686843616574586232122,28272586361239190865237670982383096423277633926391572497419600450949487932,1897365583129239525719184970041735007119530415488460590692926349559535674034265461,10304702158946405968573386037042550,9168609895973645505203130618912120,3763488853160777663870545042810,2268149173217337386396398951803,3783299521305032704646066969981,232140323001611660530687359,127326405927637433059856487995781626674552807430741324557352959662315431364572561411349890,1897362863067482330909131734492441368096321798224011316967665369853618036850040196,301056327572893806116511109,127329380669023238135129679555128900909228999487229354234514543947578341940218373296364935,20122259995491243817070573943299466,36602447800010035338635,10385831787681784655843894825721231,2456294296310046483452294602128,231611677998022668881674269981539945677862488224044837802053833897237059739025,110348280337824833009084591246181799307020939500948,127326405927637433059856487995781626674558654195717452685995726090783418819365110108331413,3109852884902137712962876284310,15542774161088553840314512694797561849919658814543568367261405245239189543637213126039,34805644968093447614108862593113496,25962742176372263093376872839388570,28272963879483378443130956701793543676691180399765708611874725838051351963,696982702600533162113296851814684260572573,15543218857897699472734866316044118994511353092217920836121952385017292594954194132396,1043086267333478601912587840685143493296531765666245464427625932082376852875185385335428488624,1043088755103505706009546265676946675669316327875630142225315028813204261759547542340105412026,305891440447455566609849787,14006403423132898435764934128416279280176995776,127329684211039457877574188477079518896987938526189280529811979443483607578691465154665923,303474179122051077823405508,276868955662447781113241030,28272896385815518563633483889054142536145996903825666016802842319435079111,127329866632711135650172967378116020574949202746515888064230290327087105069666807080820168,232140323812314550784957921,85080896432383883043817793365082545636,1897354726405519124988293130920718696054251826302297716013496710782049940124474868,1897352007559116332515810750174705563564738679493137959630260574544509192792972799]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4520805402769244049658998823822114419635658274586089603988323336776274369325731607059673719612763831040544316415124555289142713622991011677079390446850239010921100938941204819088370755937835322069850363727571608402663324028753009152042745370153265678311267551507377371941355049494233538523381144509894161285343351079279155048714475467411066416710354725347012192880807960248074750271230609996674784802379506108415117249461967318108680976307732587350830228062291743112676514305314890933202334055156162931422519968538098028090412431730115268320190743730988465320182514356536510251560969553526713510357204679346377794782092142123677662135491137042704194672491188236951327652267845100473171577538419888024953689561744960666092822710821048900853354185443865420354078850906033040796242389949566530851718294755818400307320265158177671761256675447451009786208113960230504870288707738715231952847290913637126543479448393564485286561043017776053956896993604732216266363014560695046509827211110144367445957580755082402281641749308872353528481427352481584779191258177009942028751194397648812717796939904367620001201476828878492174610900590052998997358799198857120791426095295015909221207130789247671569911560974072964829124495682719269640153858284378020794141949412798025601004466930695534906902797854538354330472878020819328270080320202375816304034358864468292225266753018877174624741941858614776980226462285437260883738784398196861364351149834363894131918502849882086611041203084192280938924416500119269773828213206719853293035590754441245459167969883761902812825849344282470420007769631649796429928845869222292244240235251647198597553869592254640272509047297420805112536231339456676525024409820983173199453288953957821695790568662174837110218277272890832989048584595338172265398145456123911354193747837866386970837002112012033091594407945876758271418461327831229616399685694239434320204633740527037479970003367165379539691427111661391526182351114007520957497922331315172354526377219477875982682590171951244929655989872475436765029969417200594163655818923474997183876864585852758868727543408329332546172538351223247734461962645814482429381934046213738476724274938631908704746971877829616865004778719470631698838209088712101504443712782390281461190874544041065693204855436353507409624198710017547499562173614720059531904231116085214022211993922135106175437416503427207727805713875438250982367408601112585140115387766395469396921266694160156613531591698731552457691510247742870352621957317016395284816651103795042545261024181370819835541380687634959395689569232821504002969298988451741470031840962930564760787311759960281526969224880970909654374462054336089304618959319049547147767102561721299323132214563264198958500109623764055136952255311474333408976128538332621775407681281960646048847225481757549746717843213355750060636144961634578315604163443095715028427226794413228116027073735879862443376715067688553775253552990194729517148795743491335440499960407784214401622296279016094713435360489067414754300944118489679249500352672125377621362714813111887780041447106638185577751332966699732538198793502859373125820960416473683473465786846435615851030933910901041702936019332451595631862099506176937626479765246642119737978120512454795330936778793015458033997173368595843255025180622984607394986236544598520340665642399076096342178298360635943797433384048594314832767277348295138523966533943957478091008857962520504811271631649494872157681754485792026735597796160357818626180808409172099135873573854375429243226845804133270800642172928062296033661)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10385851615281973592885236000529965,231612230407372670955898598724618281968122714291877892121552781729321706593838,28272909926673324277908976532903227756104967374127748284745960404297195064,295005647204103772118818363,1043086268183692689911998915065845981237925128064973208695442613077492207451545806236915342913,166173459780896683451999504693614681674,276871759891869934643093069,7009648574642826795737932469964468689866691183410167204275455145721013593920211286265242152078060588498034277,222469359995307095705198272,28272748106108849235114613220471163910895543032949201846751293259841281830,309521760131525973862293288,30911660040108546434440618560200489,2416686261896018120986900143914,1897311298961005107462477497093929415131252688638891845030425031821319412905156399,127329866610465485131150759865139191728479803864638154800141793253219600631534486677626672,2109692848188682590625582423912,951961513857486971671557765763367416458753991493836424432038634126915081974508715693199567056153400778603,2139382855178826843498389610349,15254075620891415865506705872920431,1822441189131085194763027259317,231611567192600728073285500020227751108869037114212602186333873462203708088259,28272141500726418308321650506091408812658604590039752270375632295301488583,2069125490060475883376072430736828223791048,15542774161088553840314512694797561849920996962721924405390230914799223471120209551306,256320611199975067870863310,270827721035500162018746321,116928695452726765708224000588801515248752649871318,301050276284162519481884631,10142205174655927168805367458865144,980128869872638221401867469191124218191865,24340010752750362510993420037791738,231611678051908005816753733272604113777972590971467755450954019979199568420859,301050276302181319259103230,92085665541164974272851314936031669370777635299327]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 47738463396797910763343050935631579807265622841904154663458123451312952171154083720813846008242907522358160259070358134873198134915332966438565277938984543750336299973525684155878385039055927133271386000214629902016995310158823079490952821594720371677709284011668591313683768607468685171734006402045046990507074866150381421740663877043920197014116487834763983932853519548927123826607701120602460635040513206773459296700057688138226892782069195701173139995400052707287977223147062526229476855342998998356713104973200623353956553150289836133374996442233800278475809749954488065665052671031703022712104614321484432068882392379141280333510616713672180334842466064884674423556851668655654803121689172444892281295809191445807467583404566094127302469754186934868966111003207554145404441943939466601271540381073087612768844450961197023580430761587316071928759042033014771836478472269184756656059576372543218008171068007363393218234892187027646579107072781764718249777467211814596307255694563571769717543501740838494262163732161788495331730666619880239119016443556350628237316316819265385161662031608904445880225548604844689973618351122434344108310276258568142646649915769543279732243253253776179370134335156371648849580334985863268940745050686307375707181399677285919183972686645570501467752661611963466116134939242122787283625122240846575742868677817395581891596483528932223268627683361768868701594953596961269478707875528401589309585535308037335073847030768339355182266147973851890455217875893810321729206180543865520766440237148354124162651386134045341439884959007097004115050157204021483874484642155335239352704111101022371497138432214135263944223130174984143428565794801677762428302927989504244942235074926906238584768999725323756803829527181798980486183963328205245658111012677158502148395606019880441164317801512696600727162958742588625563103223765539120929048654737018704544479088057101163203782432874999755272276146569428937761184002939185719606114068916515882600167961878860312092930698546718580035903424786049399644670362990886774612012745796211236869226891273866626346834618394138971754275479572175554221048274258161514351937348208925017863904398191634813701736818082274525468276969957112966899584562237451715754011836560008498554927168103502729820923930863959886413485783259810230505202433700361504465478708907818884600051550426317020080456298451767232589306155431867752340347361740317644090350643369710044973787710935189561254197647318066676935027493268461247064148282654832286644187610455966870987461879114029672302362747945603862354816804858511977256468426659841684521571648672449392484740695350812917770664453544521243197503703114595255548211524916372453555673803746876900737553036426620714516236741882917881602975614800828747756600717288367406489379545798719494639050276477678594360719639442841729959475307458636799282484168589849719578008789374767657078067353704460176150205030009955983700528559857452176772746235158460013640989238930559559457914815992325236078)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1257898212318335824243342090316,301049538378357579942174805,40888126796174833596184628766996491959289175221413162401706613643350675848565819793479958219095760041723388174500,2080014525801965721247528984259043729514661,19797533476369583633679354907599017,100622078070477555135471625460323022839497267269086743819801221711612522237201739330446449851895062702,2297839181092961383599183143145,10304583298560925840332712601624836,29856974723800339592255804840255749,18824027328157957710540156440846598,8544730459006614336523012912440033251473447978017098089124141123635707047235840426890205686079813,3783299521305122776650426032524,274495885712890942973317999975835541906,2080014525801965701908995551081076813111700,5709682303027043301730011855023843929941483927,1306838495002627783661404677102453683691930,15543159554255606748034508664991262408113908654932295664536240856862963550194968568229,421287737797594343249822415502239275731752713687036475196174508465,231605383173950818781770969925366568636495495484778648192960094720900465172914,252573441607618231214372233678394139059,3819448341754454453,25475964284228668315058909844971958,301058836564314606005330359,1043086268183551867733904959345590133682300331432425503791500531017535784788151396189093503416,301049243176385011509764538,3179184781838330948760569815483,297423793973223811311673789,170160981320802880477821166983538057665,276877220794718876200477122,297423793991242609478181315,379619974628471217819820484,29856974723799454148540266781778374,256320610803686895212601800,3179143669062061910571241382346,299846662568260596524949964,309521759861241826231230927,19797890041791246993900453969011152,28558900509164714061609924083753426,2971186667128732985183248458196,2466271569954772120498770584021,2258274672583627942038856704470,1822468994867730253194719404503,279289906697023172663288281,211586961295182409473630682,301050276248127125394170331,166173459780907564964967657078699663840,2505867516734332337680407634401,1043057917359205851626344349663089996640375479869441591468548846412575322452767846019176276451,70000334299933334344723755685967793887992649831802069802069451008144657911158617614600317975208927722,26043881735236867899202532417642989,139589106786703696847567753974044715913212433768943,33832327020622881016240913838121456,2337507670653596796545680417267,85080896155065975120181635654026568182,127326405927637433059856487995781749295156568344356360226923047803273446026414162891186680,379621450331966111025308156,18422353867429172723648597384252500375158006269,1897362868810341900112923620464666427804000252145718212809289828774957534988739071]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1895356778911556561015063066676382713310133014935581806605431397477101971862257765789615381430607453361433789982014226614544001106707834615716355408001727792702148261051870323218270551870660097339733287616810897351075119597850080656038942694726546132082488012317007371023223791516795617960300887288956632419262299126049701244788199237907427833768314586936251740085898803082131369788335680924504358825545978927316882485181692340267598745081123908781628253892539632092060059071975896974902694630101558816355991928518419341920808726473861674070547063011381380057564385990600128342083973457217965277653000443598410939589500473195018313100123580360829793256161966190545505807173871423375248506461559837369630879501457992947488861773496213417531093042207317462117736220115042945389522078821548732273297200346505746839908247419796045125581611236534417476040904398974538213326981701477692619014162548739252409138490667755946134133739635423209325445271061098685500655235777043572642836177078646071971217091199757917288757473351117868842057502929338772631401024931170716102867512537110931592083543712696047136550604812712530961900556104666016476844710335719618057525262157991956392824809160474709650257838365192708564446061624987146485780132805935878747114502033480498190988341318782160291707616884491561408422267272112709333411479620661113109609340007353272653120322429247771765354924839856785494040900692435861013260544549217719231513128183217054462629348268680906934383805438218365785794296003407107282223125011259027718777517655254099655037461767417437260228528223316293238217927318503281646053293959440721533942403336758358713924740260531696031472259868837566352776311542272864983213414624741353290348112241473927598779241332345546359640434775402515393702766413717242355940141998613523188233448535775609362714792287549793742224544861092714130429486661105765132239659504570418882921400565680089809787334470278955001919417639260659783827716573707365673636925203625313018652040484215079878510173910927543957169916900359295658207985218728846514947203558487946803450534860949646497552736203768062679794784086535891192459017363747588826243506784800127167700173107618076983621472869118658291391945522173410479878435669678838004047660159088641336022993496005245303793508267016695750606768920675262023929434081659360395696632887620209791424857291420766118192672420097903851883083882675158827583306995423383173616329443879891740095562056177404452453986514648801146144902289586217737214683506990924345016477550025293730372888505506523535269285392782955496938848845740590401019629046699301205501448574706849393270424909909962414546484572023974098545853270255129348486430773762907611736232092304112386328316972427492629322552050674308474169287064025443261739292636492187914343350864649146963516574957813511691832005132712494350864493261705629988648421055875058915283480475808206476927743878357601111242501531642910795831447895620766591891057703246953471163180112549153725553199846250269654445970948925127107167610258152945418461644706997965977211131490028939368083537966796404)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [231612119938974743444100972901000508773969919579606503889800842238672978059777,265991427100954291406807555,252563705050749298268038062467525550600,25962722369331634563323470496048013,51426725805370403228738086498201238567882144421688598467945467,10385851559664302340881388130837502,10385851559664302376918987954463743]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 743077619191898221939683662905580654832293529945157296593442854512263092794079449568907462872507514775421839595278028186560267390699488550454627823437377026320867227910766556797392277831698627253572602699205094745305094865080113670750076132920003288166997436803424351159995008640093403700462698226102190694050124246588723203691171190371497458470401131533951966162319948957516461714965985804423487245062127955400922375364960498398349599249879563781648153578045730328983761518632041494139872782252262035089649066440959085523543842410049326463804666965842630835301294000560092449146986229615207281882542172181291064627542586233385085812570857240682448163154089252729440338968244799442818546773493112825216146970500159763322796900275907583878877106844553682835233678873158834522222817329086382246052162343447108550428724478628099635965730250205695777151612259817804698191317530459038310975008144693971917759247080922656665932506785589576149575963983116244005364778154481006069148180407701960221783383309876698080498877895652572256873191883045615408051782278506952616585991909335924709418749666790516000795986985446448888619258002599799939354931909662423546338543501458684498396796272637686026921341677678773096199666499640486220285795076604068531677896912325669117538892849932289103642811370743397328257611842651356595318504328932705366541027370088744103081238361710339813588102865799740640940394205126577313749208586110916655344712139680504917706694507121775390072780266080555695096824973711017475984186823354559738235487522380758337615965379636515123802795943214123285363238264177776906942347116221053132718641766216661018505309067677260876881759074653685325244559770347102648091233488451909376094440619160779459413305985039440047330397788831237811369255749960102456602029243633186316665788559005986719663437910204248072275882010234923636941662860737044343977241004124711426781813907487783678491308380842314622220109990811612667814663311566324905079622736612540554520001301885067196071256315410514823002139542711860972717349191911789609562602779766191579866841265661111788644253494294330476830784511580786104328000777774424960438743422378594788509063111293991731905409890425774243676206791782589792582523299893552922048416166425566366056871730843189234809171640447050968443938192995048668432429531828760533798357306293027239944276841537455317533699169966509509838344412123102853873488717201842652974785948345775146193518776533884749887511031349957752523417810017897957595001519604970445418796606969716735914415714244246138530156876650393239656186034604594999629665188523469598609392116695681713094713093840400224715377774668513329862377399018713974137230346525891882656495775291864091911813828664134582348179470277721814144390015882053677211445942194428456084099599987841044143690272197426097088863294434036326308660472631851551832786456436850)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3109852876785534289533021266944,290170534095339424681731073,167502525477800362327216208232658150403,43401632217767102988249647407136364068176256774605414117666947040274424839,44285055750156295153041296157507823326089998723043223596727750140920734728,44726767516350891235437120532693552955046869697262128336258151691243889673,45168479282545487317832944907879282584003740671481033075788553241567044618,43843343983961699070645471782322093697133127748824318857197348590597579787,35273525729731376751630,15542774161088553840314512694797561849920996864709303726149657419823475938805097866256,359164673916614238786727704840782591566914582518368829750305214455739218306065,15542774161088553840314512694797561849920997000822915595379999958778739180245674009618,1306838495002627783660961901197088123167763,15542774161088553840314512694797561849920729255766920709585326818338865878258837234710,696969406425897053925368457537443566363756,3109777922941762106782305297517,3119760032732722245079463240814,1897311298961005107460267662939155499257999539082052447538352204975717678806344815,45058051340996838297233988814082850176764523343906805072780383082092176496,43291204276218453967650691313339931660937039447031186114658776880799556721,44726767516350891235437120532693552955046870113242626518132581919349810290,45058051340996838297233988814082850176764523383525722623486820754268628083,43732916042413050050046515688525661289893910460869008404895616103299163252,42959920451572506905853823031950634439219386255985925110717413390233642101,43401632217767102988249647407136364068176257230204829850247814940556797046,19489294636438305747768312520486366183469418038703143631229069245950886584069647213688,1897311298961005107460267662939155499258021319812315897723504033484990588553143417,5500250407836528112455320900156597921968385037922252128613762321359995,12283033731442764861839737904785907356667828592903157221449970170949729479533183903349303335330941,21371255125781980785221541242721647128565733250901324121681723924258948343008867656831,1897311298961005107460267662939155499258021327788819944882887659601182745578185856,5338490727833624273687318809634480138169960990151733317667065573942401,1897311298961005107460267662942151212774434461369058671826010314636989150261978247,609280568304282927456269096836395441879170763811665213133493269103137972492469428393811214934743271908491,231605383173950818781770954948627380280509545681212168316328982110121903662220,1897311298961005107460267662939155499258021327789387891977961749866941664220947597,15542774161088553840314512694822102735048167107535328639598680125464355675336621401231,10080231883669153657153135020337235483867229961338247497860351328037021787304537711995419386913936,1897311298961005107460267662939157326447316532496893080643599387824235471742936210,25962752079892577412450065121813653,252573766324363188656331305122440586390,287758586387105632583099543,15542774161088553840314512694797561849921710690026745893340144730720227765017267807384,15542774161088553840314512694797561849921710684580899930661987245422552028183358481561,84415146025284373169870118847404483740,3109834742898240070094595466399,25962603507745050016945417319621830,3451222058932557354994772934899073467674271278611592639792331934147851,1897329391916687169196392231086267611957657154051204823088833799781782642207499552,301057655846588688633406754,24340129601038763005572956227249443,24340129586531653062113214096352548,3050356800613450082207563687206,301049538270257990450390311,1897311298961005107460267662939155499257994097223692478525052244144080615186703657,1897311298961005107460267662939155499258021310506421843094013202515705600776742187,297422908529495077502526765,70000501406170469619243683335053372443931650354986131205197772507723236089228551952622350352352814385,3783299521305050683868794791218,24339961177118580614623372737946931,309521760167592153471821109,1154365404625623794644393549687328940533046,28272653782499025023142797211085052929893654450375602100622371958788728119,28272653782499025023142797211085052929892518635437797607078630912716711224,28272653782499025023142797211085052933882149734114495786150751029681202489,28272653782499025023142797211085052929893978968929260527349155114809304378,28272896448349914633789101704814029455592278762343867732775993596028659003,34093276356190658503997,34093528557769791251775,33797732176031713469762,31879811257309774587203,276876482852898336198141252,301058836402119036642305349,15578752659892632836814064888849735,33507798548936882687168209103529288,164841553853336783149790361175124125001,34156647478486546852598143961933130,85080896363065285472934571116605121867,231611678321574938978628371638387627584504968551783351248941309410662759540044,183030493772962572867020981830724866718817785293355083172589728215171184774490027384382798,15542774161088553840314512694822102733220977785125974167890565472899037751648254436689,14051832778584595841606378505246246446956707251362769285950596377022994872112863135147342934353238,301058836456188620181382487,680641837260637130753822843051913214600536,301057655846588686485726553,5709671416649757436984572113890676923577050458,1897346582676113736768971019711659455237286662800917519910667326002666095410160999,3090490882948668574283044218872808784449413007362445049957437783385675143802824041,109625290238385477457649492281969434623558860055930,26043228021892487421968038851880316,30830500674212757795522683602380157,231608916922003560496791125073976636731090643996099566737877092310983793452437,231605383173950818781770969926097810082444350359059635225948221932498145813954,15543085440985231427156775269882366159533511750589646457460619329089640528217214559685,231609579489652852390914718810539415325534079302560895094986387913309278184953,229721734231295559160276474,84415146025286791169137350492324013567]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12971815806801833567594148163162657681996333528463020533932660069468652251571122358911935723023212153909329872512594767929152924617433267012221930804627087609519154627473679629700887986076855984049496044916135636583944851741771885059295143641959130758914121696459486065353962062677103226817280238319909018500994718176548105228499075116212873069792326613970202516941379140595700486223339511608372872826390218051024730433073718633800500580065120182935067134596801005214560813803516215086873896259221811703301717847258290299449934562358956007472647762271211834385879370619598901743997907138650678651656941644112072913768214944336776086577363843334559426423335082733033167974590049790581232722529293098652367509704747485644369643961390546756346471336023048000362046067681093253047045927940454415932665233093479073714789115782656860103049435205869760398792416540277177816599116185258302741717911612021330535903822254464012343174960624476148004414068085284499004329645909331892994323204383230298261551051097331513139871489869480564095842516800250548553621326049731621551262226732917952112215907378202115971935439700560708654600010711527193910022512533866657671719812787724893454629739137277407911441002541259691366182008315080431645479631098214956198509666704590603453153784976260434037705915363613269962073240883096265152228151190028116994026492149158972824679522745439601672804486739933760533249952374643288256683017333747583337947115014368982082468413199632691451067432757470676070624967721307294507701571818348493762562806559254587342106930059510141557132659545664717538117176102568366588572825098849224527662157275312322572578118506334006912244530798338469189555268614976030379436229555971667031607083309441605924119585597329951968320939455132719707566254748554396055848426430840366096992621134845787220587541304371524660321801501059687872892309311182704238944541975427899989600429582747071881894665462118069251399968044784052523419010838475260515962595530451838786539328623366633131580454220321546116055799906535396794435740910855748416028521042141256982960189960212640033263474567155677448737690567820079033400023755590018991577099249445148413195647611919295268953405091592901051462974681917672142337849553680398825233598171520038902680684269702234003473622704334092974523198022599465681392655382138887406169660628363099511228510117109964548805470679672932816670863418102215589348742543008366968435782663564518897242808458397322726498459696770125516680768532725609564819116955255260508845734768093671765822793258822063124743870707075968877877771322820814092276144036047347293003327494729872923821627050354984953488150868478536865988367080350132871545307451542607573782873545952587582980544292249909719234156787291115298730112690264164072135964808094209001478159534621856301477807671828575893971435504766347584007999421582200464521451375593918335166587773712713950135943403641588434482664679836313118478585513206856549665327884026850368679895051104109715404825969883565336732405039375376112435052416849263865575431599824637293772629129820423478952861614008221616519638793990388050652731022795340108449519417563993066442710806161861995317444371658620045031421594643038266108927993480377952509936801687338148334092380868174163450096755653050749788332293432917140339498331969933232496652763051512452878186)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [10304583255039596334212659381970432,83085918029501875296233543432043669020,28272990846016884637188352508255165987912737911134164899027033732110624285,5174360963117194438887455758878790776087782948,1897311298961005107460267662939155499257972317821358880585540381704234340862371382,301058541290275639657801294,676472910569617053772992365253448770222820129532173736275764489305110302006927249845477433815388533008064,10304424798714567805537467998578391,28272909951355892637727066799763136847391760700335188975107153269645125343,165506330457177641579229992759609927456,4120019211990746222415688181537,15254214270175963456093280316827428,3451189148037892859902545361598827966617911419242503394196136171677477,1897345676062713625651922825034308315530430096977892116846437210404295486261700392,3793201822804996341649599014697,19489294636438305747768312520486363187755901636457932085817692827737913719591275374392,309521760131561157966473018,3783299521305122719464814520124,309521760131561158234908477,3451189148037892859906930178748483356288102202403392588693951139292992,3451251682433963015520360987681280875230960911654565120218789787739971,28272141500726418308321650506091267250541099517575232651937553841975994195,3451279651592063597206248358831371949346741394176827499619433086986190,3451189148037892859906930178764816909656918333405814524763308998010831,421298785790905728413972352108271025831712105965665067995185293265,2297839182273552999923379873746,1812561849104189969186604656595,15542774161088553840314512694797561849920996864709303077063025247253357634564439287765,127326405927637433059856487995781626674552806315698616124617993583193914908710158200874968,23041778044314926414897535674623963,421298785594734325830840864115157708660490892843760938941808912349,609280568304282927456269096836395441879170763811665234087042511125235493146176573475780139522186212321246,3050435381382128947448821458912,298638475933664552598546403,3451258265255759402188640162215927085013299763646880750733459350366180,231611678132828988654834461193289772838600522596853953706813842219283520956389,28272438079887016979397594271645192192882552803146242016025330120937187302,28272842465922184262356892826614250969829677848591941314683168973152069609,25962742176372263093376872839817194,855670265427982579690732695431210399043781528133136590987044201108654595911608911555104709861258279430124,231612119831120147234776773985151602078177759432529029444154618034357930305518,28272141500726418308357572024173771185514791496916751586300668154391308276,29856974723799011426673701659518965,1556422812325475007342152362432760897708918387879883732650115880794284403748476891968958638070,28272141500726418308336619936700995361279423471154930952930880705455204346,1043079802070904395655753660793407259543263370591469243326926094754181384214816861897205491709,28272963859738127861828732043579163668697499889252849156452465323938162686,1897362867263905879312231130079577474755042588054839516491519714421910857191794687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3677077474796067771137089434018068395224531283100741819735534318939142261912550112464110602824101468309432062377385338034038915480524945151365281241527351808308890979433224509997053792937344981909635851014672143915705361701397382412588938150299138236565795438550487373912716499527205004183144931405693048365780965494043099663930122129574126111125586983720161899279507726353667995633698194883433955691215483997305117342842611806646418986698269157384690755023997995123565456687232795253893578719792315519373072688661697007996056640928517275558836413381669333952829017408845899149345473887223104830199800031481365355314962674967467330776006737603516854577671252359573509660255703471033851090971894853851018396020146362147153328839886905759131513372400087801257858929828537015162933741328463386676356698758317159397504030487047445596686396330093585947467224210846557572998289294688363449661264435629442801481865157477249548399482666264398476763472413308536967359834614461532003104278980026417341296930359486100592198486548545752286347621805193799254326465476580159663110907441785528652536573258462748211839272563857962225671106163014247615495621014741413852883605557129563029947453475240654783480277734055701956208156007324173236790683169756847061945179865259111931466210797159968771368553717912077353054504321370007477834444895437913864548933966343633307105395376912336544653100186262072882174725746539540019022414165893654426708983803356147287838219795458302287303914269965175647367761018162790728591484494919755818148008646607124517771279805988227077622616700320511505208830067912307637748284802648870279809975907601570455462443958991375687301561897007111428594720125294139832244172899010266765124971046490479183029871271988708278925226390494941503319228833092408938275995317905185200975943309230199882650006115867618128312591391231054952775419783304065297561677320877369063763077736721133674471869527894364575955897815473174717127414195619162857983395395676620381175205275503498362639219332079485734863662437680851647550233058546101416658235598316049033986238117877665404726521093523094797216296737416879139906303270504316716463625393399817423437331838886361450963843350372065214385084644152391815963303025355945633558896819182761880102980104242823830070227123454480536414423528885687430281554927499617433549570928661768630735884050148093203071616883210370012474710321929833831646472387542909436683653772531492013518761354897843771316997199591723986217502941417173310506951956010055410703433654822902264551622794605619205057701924415530496990773714039247346265886350127851310438202849069317111688400308958732223232957731447381418550472466394977553634750952090105169189041855412508388994163514526364133039808342149772401775717935082568810289508486453103383814691923208440836328906973056289250103802781392776045097773104114573034669930698600609227589010365418573533516128472845773199190834121629573739536885145313286767666677634977846022984788612121079442814136420143044821122512707474468664225997285704150634719865931494780201206504)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [85080733578837806386502371849901877344,2436553755900015493228981954657,3451274715078391633588487893873809932840328864361831307642996480288867,3451289524619407524442501823918797236892076841602661894066627297945703,3109849254287756101743765596264,70000334519961070254367263836629336884356772926580197147469080751606074853372779339235013383513057434,573427154290132456610173106411182099655580887577553177013526035953587726351730534083222062585277800491168,3109815400085126236027799709858,28272963879483378958061431785029914209671773195719683753059402513015646381,15542774161088553840314512695410584016626772501520831514505723648887695052565260282070,231605383173950818781770954948627380280509545113304699414082210239598867949784,3644650234838872595242509936858,10013482288796625217078290592019436980285895439028291392292126595521049973132547436857325464922335,28272909928323851129634668659779783739728425164156335021882640109336275170,28272909928326261536701057145193096682866936908060118326373314298589227235,10013482288796625217078290592019436980285895439028291392362913303289818469838818028023188395043045,231605383173950818781991685205500892688960560581500722120890491847861050026218,272037975092747905303881966,680641837828534723941344348956077952313586,3119708038295532744567067093235,34567396893875181340333159903421771489038837290227319327058916033811327220,421287737797594343249822415502239275781278785560626494645768300818,2773112635984218767575747275028,421294969116879210728936451953856736445039441939116042614023137557,28272909933262775233184603925512225964272540857413272861173879843572689175,28272909928323850614704193576543413206749373831332237407650183425469720856,3451282950837373252551417795612181703934898433883374866033695522040091,304677643984659205938882845,299846663288856344759380254,28272640266322180632555434552678424787383449898828655845247290627151112480,3451258266662247029702372175084617386203201924951752667334637021047074,3451282946819488691500205060842731383422254460574211856281031423568175,297423793991242603572078897,231611678321574938978628371638753226001284362351063994492384764637794660526394,28272909928325458165758642265472212636754976064378644976475726721922115899,1897351107351089559497843684440651104878843964915739753293776863839384503682607423,28272882966733286359717926940885269499632742184631698818670361935212718400,696981372966463282975254021078151513254210,15543196604101905040477479597240352191433346609177085565652654071873521923235293440330,7133802969120090443,421287737797594343250268484851389001262262767727991214302213450061,231611678348552992824627062969875751250606116362713983464436252162719757904209,28272990846016884637188352508255133312829821007778518750915094764659681618,15542774161088553840314512694797561849921130669180494909888506634133111828974133750100,11151712112846476792593413095096084874974013781,3451189148037892859902545361598832620295100519496372146349260240333142,3451256621960987091125248178334279740156237408848423231864485526645080,231611678065422535549550869468573483290946723941411467760936654470043390978394,15543055800924153176002534094012875424057786107823874512450141600981361683573001955675,127330109555257322547670389527878886790106924823536073626663725530969766245967726919297374,1897360151951143293211973223393355585326727780730302592534886159199572336317835620,15543159555160563877336662863027781264117547031511260838965728823081157148035566020966,3090490882948668574283044218866811877856034979963325413736133698071238170251274619,598938176717083698697919056341292748188029,25680714168521618991487,304685908990877877084531072,3451189148037892859902545138564140763642938529678102503254357348985217,34805823226624287072301441459661186,3451189148037892859902545138564140763318350587304259529435294108232067,85080896432375421300968255113074321796,189993019082699585857196333304780383021108201645493619707535724005275806246289048239090053,231609579597499221479554675570817934322486620238359552802487790347855626250631,1307904423212667704817401988446816762060633254983769854140110127371096104029722087370521487758,18499786111760451003080585176000913,696973397761173752458366480077894745860498,421299187329245390578409814946541382750251087726953046840916060567,15543233679285453564432811973836885734010948285359042403515498876428228096369378994589,10142323978210382970821081371683230,1897318536408348134041350211956921075782510614920708361896024143038478903126796705,28272909954657346947742864343202874249728633334839523692891478164866607523,1897345678823735687019163262328158748530771347460623500171803368948620353372170667,28272141500726418308321650140715857921138602215358083781833075776077900253,15543196611339794054822104336953650298002190574031535027949203244906565012477325879774,231605383173950818782065230023127659785194490619592762717220348638747405068767,2287990063768978781201242532320,3451189148037892859902545183192853750138989528241215698841410823203297,276871021986051799087098338,1897311298961005109108584656181733674988823671427322024371013622844545452182088163,28272977343003474250538584977811407298853483607908506965263613448567400932,232139881090439204602030565,299847992139194518105270758,167502525418376822147102688461461039591,231612009659252011769623207676889594753108893191913534674428043713170063010280,28272977343004076852305182099164735534638111543884452791386281995880638953,1263255766827695813455123735332400299157994,4129911850349087022102288148972,231611567745348754579333280997088370869541610689577999954375800504150257838573,34015257186131936237338379434528975773825859533135755252859925212773493230,231612119871574876776224373414332971056420842895513642833449411035913952438771,28336793219106019387893,1897366485987941390555048377462097571241605727335578158681188354299760554645137910,28272694248752924356102628462926622259555100245309684939693291424644868599,2003710194002016743724296324674700803746297,305894244352561382026783226,11062117049661187705506222926891358317121546747,1897367392490913520626718155418461193393929104047739498633814838826693826943658493,2248799232092736440292487699472841008359935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7510338181774974762247961274974433050771157412630183699361222870292537607328468554783321772864881238296038276808974029849529788902991525181436775569557667105756212628670993898850475033421689457044626365480611064082455775376262624075912080496532252683012702368903245529801286141704633667024515743116664650691326643644136073760084402069490281811949278841931157514397994127857934531150496844215662471723743027973780940608985487484523871407754556359929632536439865661923062009761017338160063473183613565391057046398799630601264925622794735963784095790866990097806763428991378269635742148421627048441412933411782244781682132651239800555838594999616111011923836729225730224350503886047423923590497091187449874921147697799972708431423349698538780925034196504067278362098291520160869105915934397398706407455942546998935913183606631771027229910228302113812088937490830922551847046848553091514492699796369324829114698124709452751530393474625072919495752834694757334235649589101232680974006985090816923693439679832870910931904071514329198351119774854810480827357304340253561258373067298029890395487750315663769013181262500166626388925746533309577394201804706704995849446261439251832347465671790816126136338737889559850934115979501060426594464279254696492895878951260816187857138742450989808361131290741964343912861097361678154202763178065099082173200301786230601925429255992895167067236554936863483247850385322385602108354753139846735960526442843128557581186605383118374673990297763740830446613076348309919495035178851698252592531746714171741023880766076334000067980654400653858727130173862099081943512370443872178956634005341327748783116440674294956331411596503966762082455710256871751423792937662296910391530644618951724214127075566865296892712697296002484990680015086859305029776093842552712565030460797412397939134216148864784513196084456811515830719431793838424703708104364561343999540517835864773564459393506841442038324493666079413389201878954625304811441051199423867770238364329595943699242084488333178443229954195803249238334005549573894351188240052877870322860897519282869096388469689163800530874434250691173629833581339419172429962655501067927576636719361228992487371390685131090464971898253780280759511931439736707969940548988195405423315499090286523052472357053312888948950900353023808272909755197539118634539120713563235855963258972634714624776068524109281017328487594141843932285269882744126311030810843860023588198500194488487302383979250280347361202510831286294711030646860870819127542606701796671853523673906710460592380155746053182588562449440420982820256794858264453652517762296090512159097786342589233121524705555656852813865036663720106769425047659763211783070252418157083044524188231123920279468021780507014813245191974819208541641250937271982563641109367292614548934943903426931596940586171305457230079473932466782141563074337345464459043194475105617383116475021568589011503631873223138590356653922613523429304988626013133675916055421140526402568689550755514043750063943329991515796491721099302444661659798139369503007932398510467522232051857215225202331020494276824095963578687269678225641696691610682840338678825938837044876646789637389084727553366316747227619251781431186483138203938850568814838849554015486776676)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [213351479175073726508293563716667058688,1897362868810287980219589319182081015015829997832477186579842773571133889886562825,9367358125867207164518142637072200617679968248669205572143,36750094003724708784688,28272141500726418308321649774002392984141655829754547235120279778470668861,231611346336720922186167060275837228198343574970883794563407441662477939780158,1897318536408348134041350211956924364964108556196062490345867537361055507394341442,85080895838114635599865745832504470084,3119711665072991588454591212101,3109858921414632362676747086406,1921999889265803693847849063797046344034888,3451287879114850203236459133671840218228531292440003785991706979019338,257528946796050270114720331,28272141500726418308357572024307575657372374155036657681541899449282079308,8544730459006614336523012912440033251473447998971744215773800137387037132471684224649625326299736,1897360150073868290176350771407434401117432999295965071621995904852858451847817817,212686865038479994162790933477553121883,8544917886708389704038333942843176970945446516695470737776957379506210325066787714532403000912479,3451289524619407524442501823918797239001516773494937774260989411469921,1241498965264496462714210085671775060666980,696982703330798934585419044165379387534062,1897311298961005107460267662939155499258021310506421843103685347050485168827378467,28272896385815518563633483888964776197880731725467744023802622877971524456,10304702097283367730719051308510073,68697580080081631272616086568077028068294950792077,28272896385815518563633483888964776201204369780855260981362686238796295082,28272896453289441657864706592004682454457204038841061590887639291767565227,231609469061711303741894119855541789722620066957220187928757152982253660548014,4697651888779853653906118508347420533585202640023445694736922547336500563960629956524822209386759705398094813,315253329162264617011225711235511383161491277420329187528944993463625322342204951793524949421312061901530905178811391]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 94855657565763561469898340436651570177605258293368900470809236988427779884359682742310499971953850006972070434200656874161220601023074031649478535110922358841872073896741466249117985637463004493323181438484688947485676138735189710641625261745480029859283074364001220079229534394083291579869743030756091426076948538295097140238429392086737308704088227893698032628518341515918125331785722988557933130696684856021487319766539798825659354022504528608799789735322121703901393595093777369033002376437328414387764801964797889406649693441066408716518324833088348223299789282214015098342256848734098154641652373729402099164880206922035780443089517247777093202482547210549403752109377132879134117709558393965007663726384567917958399963940425776249706233388760237754668286688972413697030289994491643360238561833824474763017888717001624201904812680510643132855435149149889809231578698435161158331375572357041162268555909748385392392143918395538201426968974136653423772332895802290932856473574800678583617248255040630244149745643866573121371784577625232437568076912954588055025909241823213462391551754412744148413860309364867543962678517403402073269969450253762694033350696341393057239091736262460931622960160890032848414366122608698765370190812995607367621619621721019824045700408097715640788907492985741744999570103774984520906961240317988878986924301524835757765876462182992372303938840570201134404163666190836348575625498927308822046257268601765900866010540835134681418310366046359090575991698282235132198148881806923299088624585564147656036478336542497090926372306099285697038551208793380521483325180751681367938584260807272995362718641922276959021453352745844937990226314817324354089115027264801362184262853760330955174178850070151980957016239225560631140364930478689691292910679670056350155138861700594599518883799838033134139040330141727878771732881992874200634894466202410576647713714495568130581990333307235476330042815753967814342630015860411617211753584455800457741980020135347961578346231312542912097267925337878524703320845897288101674296323310501977409097262445269348417570533736432925262221122687295483831614582970376449158328502899917376749677559179856904056602926345254824854950956639030528431368219157284253052090362816574233745808806074041617686827113631001803755461858871195481307558350005872474527461561780358644516721928228223238949225656771895193551202169850884422281059739199504762731082069031526812641268799737804754634886803061195872779756794969645599593946821866174397805729040254851343489280625514382481977647961277403952321186761683965008742629486937214692853125648152289688272264117364112083000325727423981672632973070329858644862176580233568461771428816750348098578312575343528010393561127653076750389337109686555399783735037127693268965538819727478526157095553617170014653437050220603398609572959428619826233201718396188603518904271574004762610786145345451636688864441796909)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [84415146381817149260731663758197697632,1694941258716220061208406669244598612660412249780074521948203586481041384970221055819253787758,43843343983961699070645471782322093697133127748824320037879054499796561139,3451281297096620918412290513789645531967862720770147606196916843719995,10480729452904324297602201590244026505355237047305306539030444867837580156318128818299531909016892,421299187329245390578409749604349131996871062721974722445215804733,231611678348528308046727434023131797842669879136040663958422632013429380230463,2379064292969044461058564622117458872180645793889511472945075759916433639601909061,421299187844175865661646120137330292769627046709111251107583372614,1043086265026529645096119577958787772315944974021920144791147389404972086274626432189470846298,93547211562163024126916688535671989144435953741153,231612230528675966873378681081355126119495942427505659873767432424919131237736,28272963785682186440232972383914921635539786629966593759406598552902970846,231612119763674200412836129096979210141280564326120295053583170022098972454379,28272909926673324277908976167170941158012606539493829981238579289019133432,15543226268591410660971373424562597713322723566955569626357260091145893743425437347327]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1233437946891292129845716771670057255818305974445528033110967497478275544157273047900041955975242561083989375131600816822104950696006266014600895589437608059938906324297117672590576986710123043489502360574163226453197071446701649872024708911009322841942720356625221002911862719104608605445975053410150073378341349876801856931544732502810883694200607314025716845812148792707440921661870964529753539281502866866865141083085128608515787413158470553224429086057180638202742931446652298627252753415145092930211991379504208321811814485082387935299190834189174581044960697415807790916685183786641001123313388361148079337181857004209831131695580605185295222919387062945725799038489303487756340834757167132197126987390660532783395693024477119241064266414041184718068935847750641426910881226290526824965348944553322513943742652986661911917434102527487199410842856766380227392882235978454438827125536305013040053751403250700851045785561722089395708841156371576148478489531775011473296954482792611578192476504247741550805421922587757427354593425399251391432344705930253848222321520994715791274733950621340048960185018390109781338539066442871213164043532052567155496576049886220268246393690410840881952178834875873568358672549850053102181179833862942637693303349710519223416452164594380203945759686165539129916820991277318901644852684994042548273443151965760358001577487464130313941611844339216736112279103771985582209787319017527071453105827624865712596394030775324564102643571710395111282585770442169805006952352602271218856417146555928442895795960491788713619781064926790064682762020505131879555550536023652706694112489629759461208073951789295277668384562581523882139775934915477607131859327996263234189263321860643557504614475483097632083390302944838886253496980572704652332869592551708039150037691501207976871623416658013454421022092511260322994977484175269173910186137960408026428423911994570015472141157305866126650745084936935346975230866982245583543985656290909827087793598783540020075737631920680299073346028881454927551720412277594782948742445456771507291563410913600134064501763182816260944274251718309818487457396819158348090977058653020223252156527065444541830235810420136183144037017507253739143952905689962062576338674570909737124945384450647163683675127186169436903432859979775316995223092880264188848627550592486959120008354580050516301298230025013078698043816592122776140235886751904347213642319341028755868906631259885599925221659333247539115122757354355019314193409515232632860258512709717059810005754908762038799302931363289573019094701543742195662469579707297402402904683431273110016596090784561134040424596564715404174379477485204613567864665330427507336571094881881188701688982358824364279155670329410909817948494552516824683720805358419359086422341040955289937338890531308709034743589327033059096601182850750890888)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [421287737797594343249822404593264546348096571879397254561520692951,3451289524619407524442867288596452948994873708984622009861766617771736,231612120100762398430550060898335769549129633945153884474717908445652193652451,3451189148037892859902545138428025822707981530589877255014499484970771,189993019534807091033003762687139556094165542097873942333805305546675343103171798210948889,1682441102953463015569633340165081523171100,3451289536069748345108759363011907187096022024287560286004238901063511,296213834991799473751568242,3451287879114850203236459133666375761694470588042676190094921972330356,421287737797594343249822404593264546348095362953577637733322731467,3451291170124038411421912463518768886328931715875656776907664401903564,28272438066722177002756974549708432997711759779303932404425972721294520271,231608916922003560496791158001243061020667053645002473435382987451841777807312,28272559386482179180636050551276324586049791146453833837002137687540641745,28272478506642177728716666550231063527157770235020566215284694376709894098,3451189148037892859904372550855911746054735673324683059506349314682836,127329866736456322159281750107377282361079410763442454363655157077176408856068668976410581,421287737797594343249822404593264870936032900945446826516185100246,1897360149190417794549080557779660765787091047665395448006089234076067508163719132,51426725805370403228738086498201238567882144421688598468702176,1699093418248893274269399624770218543810252312176865130745475560948803634975266528531305181183]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 823435851873722787830492348807213789059255540599806336230666143182043381969110597182491362330905964642952337590957129737180904690824769480321652208767156083323980575805356847024881369814528320315595813673428511524203547087033552695508925466340648427155517501689940084740250808995364404937241079431480316681712970150679951177007751627287862862290725129196161906670785545387708628423124252408918869620645210497991680670496266877765401537556275148377102244431904757669486706829663789710385504556347642011704958853835041396197725969200347337296706899279200004823477350299349671045711997940458513625409704808910203239171635097402546764284744303858882838958646803377945138888922350412687347863319692122421634098029555266503465267427368744562197121268482410470146398419134355817627612649445921064868503683459050795860307835031049811453279729700398393729394989400836194577487720769685193920003716978946366318232428355817547082784000291541519520572565339594764099749278265830079002069443298794732511730303673070891608079961904601908917883040713595477527343929268453758154561369877085021706476417680256268059357861323025164817595846220025848256000827850085952699229903917506518070222600771631275356008712892115750101736074462906797542061105927329270855138871153602851590290246015893438870110282056388407279234404189577258522454225450395521661233727739584678280179834890285102990445898140101691573188587637595936336014241925189736736832589856238263813357820612177528321476133006514404191720332217788948825812141436295737118784585858339576094702572046596381055713807351300658150480310302363150867844753883201283795147249331895192043043050486817853241023024612757933437766343906377473060370519218521229971876005031277005455501328113278153999220382772282343615568526065365843946872635855330206938121206040728532079035926646368482066313119445751281629683087387685207302589793373253489859158720235993743915115372565659496494076265803529299977917104207431499233917869753457925904959577364797362309507837678450676806964755343086255141224443662283197126335536245269738601589794043348503762833219358653007612694275226255837234118129374287255705712239918950064485214706298222546192628278727446665179082009219657131834735141374600613616307771911338579234105362912714186507161154025880683989872907838867094046016317979391748722638661098650940774174779911337192240865068600146444825237410461314382108214890209617050921568378891733982159827441734253354259800989261125323656369191120372204622822058756260590404081923460932749260561741125921686260264003688799358323906773532612932449836521364252890654723972358150752360990198894871654217906312116221718652428858948721481122864746447371068542092017287881240812067029421735831621717869266254906620914613369524234710315357900725359966928641398450426716244226255250811401742667519497615374891105230136323119421089080472759043661196045029413601561700990012555182162823623367869320)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421287737797594343250090078889800350559605297184133226362098168062,421287737797594343249822404593264546348096572322137139923198947590,28272572866455512755955951904448615847249396196899715995530134440924721415,28272909920095524359076033870630796312916450725117296977985392712309027081,1043057917359205851626344349663089996517754882686980495089575212063570305032205198791789261181,421298986461989858204625306859087589351545742281512158957436940772,421287737797594343249822404593264546348135262670731290926434759141,3451189148037892859902545138428023163683924029486079222592166523875814,421287737797594343249822404593264546348132843638500440950674043367,3451189148037892859902545138428023163683557598023458804974931157823976,3451189148037892859902545138428023163683824994282936392170172446388713,51426725805370403228738086498201238567882587161591553675506154,231605383173950818781770954948993067965629206953954454119541601810092729315819,5149771101163569795124649704025342723211042719962754968800290529358316,2119690006783009591851825080553972092726534313516728266655949008228459531939033581,15542774161088553840314512694822102733220977763344581237573618064872244538049548825070,516739857724664067639889061409506259803146943953365765689931575791,345595288459116247135527980035077022004967514741049635332053017751127447581168,3179419207482927412368346735353483825488902316232552186801336020374884632254231025,34677824835423830360932115997218203896278055340794804246126266092346421746,231605383173950818781770954948627380280520179505178447644492840216123677716979,289508495234791214977235784171493816638538536122251334108794832478055047148020,2608795791721433201320988921230670181186404616511311210117030649100253214264013301,23192507267432506229614717124894965343526067150619377726294592962240642468648901161462,421287737797594343249822404593264546348096571879397261158590460412,15543196623099044640531456497320324839910727818490218417511802216983251106995947975167]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1610684309692442260125159204973146532977968381600241857014002501681048791336937115745897393476871202326116782255274749286075929020969265452771367078445337205804599640541915934979515323111166483414718264187896079731813564548082515672431452790417693794622827393836685962655390941406351424656590966414058394401588737411541117452983717361257963032006251803648798520469564559568301339431335495565157376241148864101986551305954063062171696709990343213564617984010174280119015963516348448691800339427979853190206992396115616889366367938738887449465700805834923172316005864464239170711339135322179974461003990337113878550124046113185684744718823048302930527003202442079013852829096176488418864040832094767314112508642176637148398348573453440561245575406280208965516128002791076176931398969817181602897590325017736696146259252502791724162335824441752630485288507230994720003950060541015868031239925526631512507021526522815160460553924849585346192411527588034524640645186251326273918439340123233590925110361086464289790448804787665606583329279519441823170371630992587852759792582500192924308878687835532703167441662855985624384778963501535393116013963072166595635166852963154910096360763256498956655408825730706393916403008785946261595316052326024637202957009125586433971597491437680341547268589962229725259537163573815269765610589991121698493520840531341856096732477489203646146571274023665552988657568361663657507904979484687876693473807107431416859352355601069958358268667059309262752463338216439327235753806966010989024151172438961707305183823326174800725124670153331008160435855162191505236434425285230810570514757086767116246846419679518595161958350154026711451592043919044050334295937289267979261554770228728042737706868798864004183085890677444451812599298563274529801054865617329248628432704492686616701101490597772549770521724929156621119890083200404129892774860788953302905974642424352273865407824751108590674170719505964843075808869353138723977309637323373392773378375908701069745735875733787150891113999907061050931849404815217010568744507427487482190838596961041699051951907278417639868573139456071494864653872173174429058888964615021088517660648604453657705355962407425820194177705972044222299889109121183357004649769458694411764179177499946286571221621719984365327345947183559379518571891438497309735824709777471980391750949146161898165236151038810708950738354423379651908853201749259102101482354183849302071790183747222700168524290859539267390589493580452466821720499514457653513111198858018283027056552260904305699286414366354863945263690661468841724172081242644198548066866323285104264286594422565674367876228443047508841070926058213303301463203232525244905180968877086409711540984938328257640611509303109377999946823779879428851678366752475326270686446551575642736682454054071000461983077541507001323882639452028502250387227633439245934324380322502650333851016391439635236782636906931190696508715932752105646458157)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277676489913379300383067199487455879868425832725659005763]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 324 s17 12800 (Replay.Compact.unpack 324 12800 4433782863924205728883680674119594754434071434551625523029347012796050855263759664299339543112974930775793763151106413466923631575385672967914516808101921764399970975113844239492271227250342723951031096494136308979103283000277421100983109693130161507889823287809528373198044045960402000762782588846060361401661094377893037560541587449148236373397059596302842849780882545884774309622226782605156282450193938921603214143476003361009091644859546977524955155431427520078525817830360862690079607621539847551758738505075279915052751608196902413629083718553523294699971036937327180653483808930222521865364112623820578889873970398467566365416385125119652858485524810290127304364609777130858001620904376292655067155065848760846104081011530573884579580810459163445282178651795353818677175728938112124492559132033961246867728547893669019196294197103466289118808693132793567440614630881058740034272061682825008115281130780213291706337616321479798033954052354939106144952393841924398949006174419643940029255585337994978504038676806362556037129374106816325291218812082827964116262623429768122191982540536365564352575580578479080010574356414309598885140282540107195822905525053278780128765917443466128998931006330563668187675039792731303832510649188347333162799050890373064170593239372372165175121458374093110103370715096373010850225281475025652269253544726395990172785546420444232624463635683017442855346173880445692224531583568307764577682035746637614643137846165303878680286984473250628209858693757566926395695001623164886877624645068489516531450893058408371916541636834614283148798409761978776603950792389378752801114330300255684281301513007399194109232821966173601839498317626974704931056821482942102284255238337650543933191164186314799246049235276447202935552853526028202041239347950121805979767664813849436)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350746029950126180907449694865598039874904916057456115712 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13123
  rw [show get s18 13123 = 115792089237316195430350746029950126180907449694865598039874904916057456115712 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have bit13 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430350746029950126180907449694865598039874904916057456115712 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=60 ∨ i=113 ∨ i=120 ∨ i=127 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350746029950126180907449694865598039874904916057456115712 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350746029950126180907449694865598039874904916057456115712 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350746029950126180907449694865598039874904916057456115712 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=60 ∨ i.val=113 ∨ i.val=120 ∨ i.val=127 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
