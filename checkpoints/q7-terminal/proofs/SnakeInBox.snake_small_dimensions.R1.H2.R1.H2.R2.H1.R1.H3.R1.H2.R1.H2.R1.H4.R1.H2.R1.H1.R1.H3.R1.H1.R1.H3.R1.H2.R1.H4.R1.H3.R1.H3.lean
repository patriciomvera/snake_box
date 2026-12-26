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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (leaf 79791760605869319544422404)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 41232558546947)))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112710479126669)) (.fork (leaf 112710479093893) (.fork (leaf 7527046280383705464964) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 44532435656717)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 98416291111043))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46730922074131) (leaf 29139004465171))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131)))) (.fork (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (.fork (leaf 47830836387863) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 48930482233365)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))))) (.fork (.fork (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 87421711769747) (leaf 120407194837147)) (.fork (leaf 120407060603027) (leaf 8043618172539877081226)))) (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 18143888236557) (leaf 15944730714125))) (.fork (.fork (leaf 51129237069845) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280076) (.fork (leaf 121506572181645) (leaf 6936696433977169445004)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 18144022454287) (leaf 34636831121435)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)))))) (.fork (.fork (.fork (.fork (leaf 122606352326807) (leaf 122608365609119)) (.fork (leaf 122606218076311) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 53328528744465)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357631641) (leaf 88521357631633))) (.fork (.fork (leaf 123705863954589) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 8265006124671624741008))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 87650737709102135901454371) (.fork (leaf 94019318472835) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (leaf 55528357404707))) (.fork (.fork (leaf 55528894275619) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414891845003001860)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 125906229436579) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931)))) (.fork (.fork (.fork (leaf 127005338427555) (leaf 127005875364007)) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 97318121824393) (leaf 101716168335497)) (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 128105521160357)))))) (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 129204361715875) (leaf 6862972516324592599178)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 1417261)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 26941055131685) (leaf 24741897609229)) (.fork (leaf 59926403964965) (leaf 59926672416805))) (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 1433647) (leaf 61027123585067))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 131403519221931) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62126769446929) (.fork (leaf 97318524526737) (leaf 132503030849709)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 97318390276241) (leaf 8855301943827497320592))) (.fork (.fork (leaf 1466419) (leaf 63225610018867)) (.fork (leaf 63225878454323) (leaf 63225475784739)))) (.fork (.fork (.fork (leaf 63225475784723) (leaf 63225878470707)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 105015777091763)) (.fork (leaf 101717107957911) (.fork (leaf 105015642841255) (leaf 100617327796375)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 94298575369917379513745432)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 101717107875993)))))) (.fork (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614182553) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 1564735) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 35738356146207)) (.fork (leaf 34638576082975) (.fork (leaf 96114251527134608588390430) (leaf 105015642808479)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 9371810785588751483038))) (.fork (.fork (leaf 70922862534689) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55530505183301))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503909063) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 57730333745223)))))) (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181279307)) (.fork (leaf 7181393995) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925)))) (.fork (.fork (.fork (leaf 51132727140427) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724082885) (leaf 121509793849541)))))) (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076869)))))) (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))))) (.fork (.fork (.fork (leaf 117112149942421) (leaf 134704738771141)) (.fork (leaf 119311307415701) (leaf 134705007206597))) (.fork (.fork (leaf 134704470204565) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 9150593986187843240088)) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))) (.fork (.fork (leaf 9150593986187708924056) (leaf 51133398212635)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725718605853)))))) (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)))) (.fork (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (leaf 53332690034719)))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 8265145767599913156766)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018385) (leaf 53332689952801))) (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212065)) (.fork (leaf 123710025179345) (leaf 123710025179297))) (.fork (.fork (leaf 123710025113761) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 63229100089443)) (.fork (leaf 63229100056611) (leaf 133606166798563)))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 125909316706469) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 135805726941383)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 66527500738633) (leaf 66528037642313)))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388489) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 59930564976683)) (.fork (leaf 61030076801099) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900334283)) (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 139104127639781)) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929839) (.fork (leaf 62129856897071) (leaf 110621361574202983892762670)))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192058031)) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))) (.fork (.fork (.fork (leaf 9372026984762097385646) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 70926084202605))) (.fork (.fork (leaf 62129856946257) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107185) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))))) (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))))) (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295513) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204713140467)))))) (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (.fork (leaf 9445872510601273245884) (leaf 140203773386943)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 3162371) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3326211)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3211529) (leaf 3227913)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3195149) (leaf 3244301))) (.fork (.fork (leaf 3162383) (leaf 3211535)) (.fork (leaf 3375377) (leaf 3457297)))) (.fork (.fork (.fork (leaf 3490065) (leaf 3178773)) (.fork (leaf 3277077) (leaf 3277079))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3244315)))))) (.fork (.fork (.fork (.fork (leaf 3277083) (leaf 3391773)) (.fork (leaf 3359007) (leaf 3391779))) (.fork (.fork (leaf 3309861) (leaf 3309863)) (.fork (leaf 3326247) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (leaf 3522861))) (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3211577))) (.fork (.fork (leaf 3359035) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3457357) (.fork (leaf 3211601) (leaf 3244369)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3473749) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3490139) (leaf 3178845)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301)))))) (.fork (.fork (.fork (.fork (leaf 3359083) (leaf 3457387)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))))) (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352)))))) (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492)))) (.fork (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 647175) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640)))))) (.fork (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16912449547))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 105562780467216) (leaf 13892714512)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 95668115193886)))))) (.fork (.fork (.fork (.fork (leaf 98966650126366) (leaf 105563719991326)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (.fork (leaf 138549069316126) (leaf 139648580960286))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 138550143057966) (leaf 139649654702126)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 12885549120) (leaf 13893107776)) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 125357211287616) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 14227767375) (leaf 14228774996)))))) (.fork (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 30] (by decide))⟩,⟨(m.upC 26 1 [27, 24, 10] (by decide)),⟨(m.upC 26 1 [24, 30, 18] (by decide)),(m.upC 26 1 [24, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 57] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 57] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 63] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 3 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),(m.bitC 5 2 (by decide))⟩⟩,⟨⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 16 1 (by decide))⟩⟩,⟨⟨(m.bitC 17 4 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 27 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 3 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 3 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩,⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,81366276542477,151735020720142,46182978195471,81367350284304,151736094461969,81369497767954,151742536912915,327691245096980,433244361363477,362876690927638,362878838411287,433251877556248,50583172648987,59379265671196,59379802542109,332092513292318,340889143185440,464034445496353,464035519238178,85771840229411,94567933251620,376077273894949,499224186818598,23356280871,19596021800,23354118185,27649085482,55572729900,57720213549,62015180846,53959954479,57720410160,62015639601,62013018162,178140481753140,195732667797557,230917039886390,160547220000823,195734815412280,230919187501113,230921334984762,230917037920315,459649822396476,477242008440893,512426380529726,442056560644159,477244156055616,512428528144449,512430675628098,477242006474819,512426378563652,28725121093,28725579846,398961164933269543421546568,58794086473,63089053770,55033827403,63089512524,63086891085,34536232497912903700559,178141555494992,204530908565585,178141553659986,204529834561619,169343313154132,239718501879893,204529832726614,459650896138327,486039175204952,521223547293785,450852653797466,521227842523227,521223545458780,21745864798,25503961184,29798928482,21206896740,56109797478,59867893864,64162861162,55570829420,32174977212080062009453,477245766996078,490440443531375,477245765030000,490439906529393,472846644777074,490439904563315,543216462696564,204533591281781,490441517404278,486042931925111,490440980271224,490440978436217,244119770468474,230925091967099,244119231500412,525629111111805,543221297156222,512434432610431,543222907768960,525628572143745,239722258862210,244120307208323,525630184984708,521231601340549,552018464051334,521231599505543,525629646016648,31947657353,33021399178,31410196619,31409672332,31408623757,33021464718,31947067535,31946543248,31945494673,33020809362,33020285075,33019236500,26577834133,26576785558,22281818263,66311590040,67385331865,65774129306,65773605019,65772556444,67385397405,66311000222,66310475935,66309427360,67384742049,67384217762,67383169187,60941766820,60940718245,56645750950,302267762492004626020765863,274910391472296,266113224183977,266113223659690,266113222611115,274909317206188,274909316681901,274909315633326,257312835670191,257312834621616,257308539654321,547622563254450,556418657849523,556418657325236,556418656276661,538822176313526,538822175264951,538817880297656,266113761120441,266113760596154,560817778692283,547623101763772,547623100190910,560817241297087,560817240772800,560817239724225,543220758712514,543216463745219,274910928015556,274910927491269,274910926442694,270508584964295,270504289997000,560818852565193,556420268658890,556420268134603,560818315169996,560818314645709,218839483159155665702949072,379611858025047785011482834,3723878398533908715133967536340,275657520292919820109484245,295012731564574974149791959,2416686261896018120986900336856,25962752021863400147132925538177247,295005647204103767823323362,30506011840789485172599468301488360,311907879299243541086212330,23909610725211147210987,2416152813,4026765551,6174249200,10469216497,36780085491,38390698229,40538181879,44833149177,3490025723,4026896637,7248122111,11543089409,37853958403,38390829317,41612054791,45907022089,120960507810058,129756600832267,116561923903756,116561923379469,129757137703182,129756063437071,129756062912784,402469848453393,398071264547090,398071264022803,402469311058196,402469310533909,391704363136410020340699414,391706724319651455163306263,391706724463766643239162136,31289353326164871090457,33650536567599693697306,394124871286943072905269531,33945864629959086248220,191337842970909,200133935993118,186939257491743,472847183614240,481643276636449,468448598135074,472846644646179,481642737668388,226526510551333,235322603573542,222127925072167,235323140444456,235322064605481,508035851194666,516831944216875,503637265715500,516832481087789,508035312226606,25962752079892577376412472009822511,25962752060549764262585005237047601,110874169653,86178107702,3050428136091370625695794991415,26714110299565811962169,37635807919851809476923,379619974628471217820340541,379620269776376397173166399,305892768649057683332469057,257527913381994995692802371,2079954478262363281442927644996,111947714885,86177911111,3060334074553449714211733901640,295012141304800008190693705,114094936394,29856974723800339790458176694391115,25070326037989090763931326180462926,473913975381508598435877199,2476177510334555939557612818768,494455678061052546466845010,2297839181240535331792960917844,23041778044314926414897535674814806,696978715159895089184689961613275070861655,22068380863841420033864592079065432,295012731600610359648588122,4100197654363700845708936089947,2060145022143449308805405741404,2476152119350389026202514690397,2476177510334592010144664064350,113021456735,82956423520,116243075425,2416744296976998214624686018915,2416735832577565334771339530598,291385511383846930658562408,36750364204313750999402,295010370147117758516138348,85080409585223917500413821525277938029,278084965896596592349352303,19797493857452180284986300823703924,33650536567599694778741,3268312835528038054057002471799,3060342529211794655077981491576,102286266746,113023684987,102284235132,297423793991242605182685566,2436538037502888989452999004543,308311653576219430940381569,28042366043830084112771,229723062631056051436032388,30550979072081988686217,102284431754,3773395991840173693419877044619,696981374102783336584288512231770890441100,15416443854579744614076152982016397,3119763651097492908273139454350,696979375635865440794415236090395668844943,83086161844304760700203810415336296850,478750269027835068952154515,484784271504135513069195671,1176138162766888997800771006289238808531355,3819501137640591773,696981373615926277934134157719443315626398,37783490022612003590561,2535609512110016986025940717989,295004909280271238586569127,308304126367774272855937448,2525627403204806843238224007593,2198811231504886504404969623978,267199172274832460008264108,113022505389,27747218134252147839407,2535609513438380717716632736176,37783417958417406103986,308303240906006947791933878,2466236504464184582819367489976,470287788290532664729211322,105505984955,20771653705709708188292620749050302,8600633083084023788327799076557248,470277161668759962972721601,67797605706495997883648211980384342469,304674249297378478763020742,309522645683378482124132807,664302963572076130396118206641637491347915,299846663739403247293075916,2139382857244862184151906390477,1881890119114936044387171766734,5397335743342004877772968070774013826867270095,27009186215327559356880,105505788369,3763492480381354750471275680210,111948763603,94768894420,37192869928888724754902,301056475002715806500065752,2198841456864400492345567285722,309522645683343295872209371,3050424501049752422387882791388,37783526058004213338590,111412810207,102286004704,3773395998924588214412358717921,111950074338,4129922732009881355041239863779,102284038628,3773381483992414502928971338213,309522645737421677652578790,2416724951802412891149093212647,3525797111177821447951515521512,114095002089,2535609513438380746302056534506,309522645683378480244822507,308303240906033340366393837,2357267556681259363553881133550,1881880445346907620353327534575,2535609513438380739706865816048,32616672055589132177907,46773449806549502104435078530350984275945695023608,2515715418195150098764623778299,2218609808767145331504047919613,2079960525695456527984223687166,2525695103050705262467711963647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 205687927655249065369810875588871150383105264809045028536007950995521958897386384033310681819625677554758668601089753675432224106561498967048828357417616804412617439362198669074634465265416270542814568739804233757152578508033354900677485851154234459237338771442248372968656000002226062761026844024510039809077583841084407296997539717914323326987507915221932611811084432460270715491549862361918717488420097373638505036018856462573165674092023079627314524212446575847939453378980021583541365991380648820289986594537291314642339870521434198542744096568510819414928497437134027024483570443118698958347667028966733769256775828805239686998031582578291462564732951943963461817899862630411037738596987294458399539126633327431757845521702109137155155007814934331394743825545078198141797107900108350631399504164162726302342375321948383897163023033025134869080399812394410406104075043149713424506254009420758650283206992146337619473254504957836681478715139174209879105203763610499350659940818096065023274358289745034531711925418572332193183305366515512433259756735325063581715714714373230127428206250801884942770274492205818792853333346383883675029446063561372460255740791556808034735315877073963723455771361195452047547286026117667842674908066244289581026284730965989995552841037386048583043300495664929153170725118074121189056896467727559866629363232806460418679668529539292108831295319034600336613957299353763479220760409957652987219350992323686966329650462346124336190148187463165587569473152678094343162111843171683637360067457829860414606789551003328038218222024471348836032368284170226077926966099840894903412123629486533631369107015084457038190874520424474559528058856785850689849417473642096068133982756666011670286872905598171286086823116072726203936274965608162133675103162279084264071846698314943576335620451516058561715487899510636726881402468730777441936875441671979559635981422376531394354981330109117203964671993472019807466219664886286208918450202942363580709517910882944632998470334435801100057397967805239676251949779763158949941702274779298257090977832679891760643627816244548133609434799532320619363391622075145095200339622621111781524459512511019722784358125604539836346231859478040428617123347986908246183505724760909629403216438155174965315763446467668750802573243104699704160158978773630173292234528110227156242056550306483232463307743071206729838424113885355910225394849509549518309589558719641043798498056186523680447766071558621232475218612625369009824624363393815712371370741780506317090322426424332089744918270654652454088215650799417774664673853405800010889126793577497901359636589755565245831254082962766348467327974579911896889858517341606811424782185460001934876433525854490232919493129524934165474551375603709033482230752752720018953560060798132032021344291166615231964908609289944444018000629019251477272836146124197945202291978574739723874766262238815348171606675582747373381992148497320115198092363570340183473696080010523908944971119156024439584349983881411997529293517160561466458256984388949390174104339049017232025099985711442111369403121428983174935378613383445016104586244467590755926854098334184674368428354845608916011850948178814265720063042729461308065667668606616796216646242945376007921044407187113322778326179807461896828272081952163553855123172791386499239356454092657607797889166542225679933896640741234869023683443488482685470171168841717841318128607275653359391128352580499429806317354853722984072105226219493979168331773171971502344900764363884895434471984936278975544059409114357107813313136583876418731955632975277059146831050785640158467225532417433822386184813454932262608901355161954641841105210610300216074354052170270503652660354806619844244159682633289330992845620090359802110855203196092944083743071006819781591928624216998807108045458295520921054617418969586319261331843439519047544979882409311261481802056745274352705395520146082288922793767322032073585809912398195124212522157169204453781047309113238892953230750685229482838527002669415960534663163442190327451619152886907199644751855915870028794281196944486635174664456796921578899783941948607662302627255599689407461919304741266873506681882796971594983175921108481758628836469628037320495954404011253748461360008983826693374095332859839559275869982501513450883261623560515169319674036803914651855799095649846637730963151022360253041444093165570)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24501764890804411174507751487771137,1733320387077744279796490441219,297430878405763610013012484,2466237713242430244858865783302,2357267557714277038278685790729,2535609513438380695724521132555,25962752021863400147132925269676556,2436495720376259463441191571983,2466273982050450724810612576784,308303240906033336071000593,37634654943360616010259,2535609513438380711117683921428,309522645683349892941976085,4209071094055505535069445362198,295011697718145550341771799,26043228021892487421968038046601758,2495908377567178661045159596576,3763492480381408740881655829025,3050406367162458202950262493731,309522645611314291016176164,37192671561571062813222,2476152119350389026202514788904,25475914766627096899847910121706025,30830530399284500837764638853993003,3179170265135377921183987667502,2981114373781908800883807228465,2357267557714295065874019062322,24989077542822864908519858592584246,70456386216624323759461067773664432699,111946928700,372358007887384040822149694,115170382399,94768239168,2436495720376259463445487063620,3367340786149004507199608328773,59818018515166774244110451217749119562,3109892780192018727675566035531,116242420300,3773371812585659403319759999566,30506011840789780536677421177147984,33832208130014993213360860153287250,479948568225676996370371156,297423793991242607867564633,101210690138,479958604479581744309408348,400169500385016218778800733,70457359891139638563532955323616924256,110873776737,86177714786,696975387951878086046353748768250269405795,115168023140,3733781910583005487027845075557,116242682471,3773381483992360453135567295080,1938453072505124126963317885607733932200554,30830530399284500837764638853993067,28558900509164714169720504127623788,308312981777792938081489517,2535607095586705433272448356974,24502240263406274219370601326875247,114097164912,37635771961429442105970,2047375332365407694500056957029573159162485,253228318989209752806616308309103350395,696981374102783355927101626065835537732220,227305210955793596409877117,276871759909884336914338431,3723878398533908688737902826114,116242879107,28558900509164714133691705498047109,2436495720376259463445486867078,115169989255,5709671416650001142840271284790201343992959627,28558900509164714133691707108659852,30506011840789780536692826153063055,85080734083956028483959120700346536593,631635856185396853927771860908292044886675,2535607095586705459660727423637,696979375635865440794415236090395400508106,2060125676673734074760981287673,213351479155282403686396023352931914644,3109780340941191465814249509781,30506011840789780536712618435154841,111947453357,3179160593728676871368181158831,162184964378319173067663356096038966210,3763492480381408776077034001350,3109852885197285618142229107655,114094019529,113020539850,110873252811,571742174032912832430850755511723606807500,24339961177119318538449306784011214,251480184924657298249782223,2268127411667032521142139196368,2416716485041508486718147040209,1822468994867658184605565195218,4169536812676645655884194386900,2357267557714277040480393302997,372366714822651027402134486,116241765335,30506011840787714231125196656088024,295005647150034184015811545,5397335743342004957008384139956039195459458010,67797605706496000835523644320311874526,766323411707186150638722101729964061069787579163251679,231611346997318608388455587757340822739236220480869987349774837534410291975138,34831632655246777521124,25475944477188039748974511996179429,3050424501049698372594478257127,111949288424,28272963882771977150706979203939454894735673341865701042702144008042746863,285340734711801393967174641,83086648750900355681845256572353123317,287123632921345234632269049637967238136,2436545287220325404174139560953,3723878399124258614864468775932,32470161148251430589438,2228553225847193157074456024063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 48800448183931347311540963037333797473968899303665065766779436460717301894904639112173628047580163867817789745570778072490791700104480317950654095239403769063082160728392113271167672384651226182778521309585131352146352751826994242863185720601235407633482372681792093030887961827315962095977582955789823778730113235770712503869492355589829557288787432949393714958368898226719214005155863342256523815157330581334704001654189923208059672098315426387728412873125343804652323794130002167432543702740677087983276371323681880556429271553992335803636940706914503379160756518215320933706674737390364328664313375652373011008373870584534345247276379458972244516928892022576501437794240855845395907521588168812129609087836640156828921594972626946330824818897664150162187941722044658622655132425460148712624660119240490379496592055927996659675317214711399187513021670092935211153853540474554625676095873962899047320528028734150226573647131679154947537494917649703701825263151999442461194389684757032300360756263099186799470243634677814958336728485252112604424534554058238022555665602725509647183152968735428843851473422771126115205562612095725045914979531420498565014170101514946427350640550686844164145739638682595143059044587313304639213966904595915326050544720823073763117846491168637864496712860684243709426402604965516684655760249379423385886877967783200909605337002779279936645893997092227636380563097457607700022228716729940306226874902718937379245406110970142237332794904354968499688313678066723361139671447454442336863740001215636776740257360242166941949288255056213009653903172881169206810267386082103193681287251007985107428435220721805743140933539873216870805466843392000633227065536244473889930721742061446685166202042421213743842122195129423756937752822114553126493850163226177990011487964802007234753889387378628756704912389135944194189203698874908059487666642597207476857196353826018998418958200276562373802057394888509048543160262296388442121238709458882882654575722938871630810019921402014557187978012181623548378294321160620934224680216750983026252965504219721153489835377592251239702937700645826501670854828453795957806048255277043092669639371928218796103270894419310342501381083988493456960097809958575248591501002101043046574306161297088636254639691293353668850688803014516880961726306085207958128014481792883709741350184216290474926474985732560117864243715083221339766014815045454551427156227088532425226638285183605195258849752451614857004213908051883512881480277231424055330824836543370485586661866361561072832128451007531743040656902443401754453191611003571044199818272456009509674762088630741293289241381197632200429639981549154860953532436442308416065314462121341118009437833182604692657234170803360620980775526697804764545347794340409435845967721089579354763303917760008507505250116907511224653094414044004000252524372998982499628576059302283425010968900323567016238463574157727624797932216383163566597583073765420121626306515327394508049743038605208416860306104647661678885016757760617414551339118625465169883692863723673867639901714624846111991740069412164244876031690727275654252781616685920790813016307363237064332743535152287623863946015533661909477744791320346158160099942457201115091728661637508141740537991190984415498834507953360331917931453408232928572807712319080060119027505342926668929118575921445732832)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2228553225847625515833628431360,696973397761173752458366480077895551161347,454574999821002989960434693,379620269776376397172642823,1747775316915505365225059051482657567085582,37192743583977506771984,696981374102783361978372380764608531010578,114096772125,2436495720376259463439580763166,23909826915584906826784,28337117550869238256674,29856974733472189105270564448539683,33649779844097590301733,85080409535713575534448343484636206118,85080409535713575534610490663407588391,23909718829193849738281,383168100815253521239532163320635263188547134939370538,232140766444133314494665771,34684040540910610682925,231612230407372661916774005083020669491004669936137536448839771069325025645616,33059484033738884518962,288967363785980987213878324,16772098722737419833344466591986353492928369722,32321614270791040504892,30830530399283615339889356766090302,256314707179050564649096255,142900285542558378409620443510306116672,83086648750900355681845256565642007618,696970071039894946381681397786508253992003,25962752079892577412450068075025476,2436488466673677744489534002246,37191554706249824998472,34240472037204135482442,221258367996216803391902795,37486702611429177889869,470287197922664710911759439,30830530399283172113628429471355984,459410703171527897864082514,680637185043761743939122031412482794525781,33060384698677232178263,3451282950234845045740257871068444702897812676491529190631820798366810,3451291179766843771252462288583748830437070053866644042286471931401308,3451268136475298053580233448916140184122558649523845827654100767380573,3451268142502051407205723206461188655453020548507720896194425740760158,421299188677877386597106528909379965477277338704518358686798091359,421300393881410580839813185380949221349229230356763695781424567392,421295371390864625918012799536203424880733099521713868040872301665,3451241811214865812642120856263573668662905057240940627878820164572258,3451251683036883541189982312011352778974091155623750688413559066891363,28272909951363928235203682702877451298462978703419483589518788156605240420,421297581396596030627817434323488626284529200637666587422708110439,391706724409732243803739240,3763492480381408751883483223146,32174472690159508329580,34535655966783267247213,27451890065298370401390,34535655962384952005743,31583672463447323907184,30108185121534821667953,36159672105764133966964,31436639013189729227893,3451289536471188617029660547355890490079988723674675292806141416215670,340930363327552033328272503,442485446296811935570007160,336094070185633119124132985,319167042423477278177629306,324003335781555780356019323,355439244482730615270085756,285340291935918021595534461,2505817944724565500779637281918,406213243949297436000261247,308303240906033340366492800,279289906697023172663088257,297423793973223807016080515,3723878398533908715125376586884,30830530399284500783604893213955205,3723878398533908730530352501894,30911660032861337989466484223644807,35049271596843900279592537636476040,696981374102595161235098419262847787504777,493256788495342665231176842,493257378863210619048629387,4090296556919147956344774661261,4090301394983969988251246466191,4209126711137056274081923863697,4209143638755366494641562391699,115167761556,4248757717651027156438692467862,4129886453165805148516367045784,113023030425,104430277786,105503954075,475112864947218479671547037,475123491568991181428036767,106577564832,106579530913,484794898125908214825686179,489619974782594029768021157,109798790310,421296174957978442649980472208889729993777686765250970839485420711,421296174957978442649980472208889729914549524250986633245941470376,421296174957978442649980472208889729775900239851024042457239557289,421296174957978442649980472208890216791415215033907229971902272682,421296174957978442649980472208889729706569551840398287875818755243,421296174957978442649980472208889729855128402365288380050783507628,421296174957978442649980472208889729874935442993854464449169495213,421296174957978442649980472210219931565030618546901211766213481646,421296174957978442649980472208889729706569551840398287875818624175,421296174957978442649980472208889729795707280479590126855625544880,421296174957978442649980472208889729706569551840740563650281378993,3451258265255759402188640028335225332885283979268085768412172674602162,3451258265255759402188640028362455232992935873382456707945545942340787,3451258265255955597537196825874378768247219800721956782938595974878388,421300192695449857146965771688520080719513072529944141688160556213,3451258265255759402188640028395122340217345965874940670258997301253303,3451287887552010587335859291733991386553241128321530146779613256651960,421296174957978442649980472208889729706569551840470347672639149241,3451258265255759402188640028335224667865637894737115908029697508512954,30255578934535570724027,34682797512225863111868,4863988756925355199,51426725805369306701096675414509484098203082353409790638986434,51426725805369306478029333066956484321428522382069397166920901,32470161148247404025031,1198451700629332496592531133643,2505885652097600298778958632140,4169536812676645655879899419853,295011403236843491831715022,19797969280834683930489893802906832,2416677798529620899475105158354,295012731564541987458782419,19797969280834683930549271726265556,3451251679621625266663448123291543855848599971742222644749318202234069,295012731564574964215747798,3451189148037819273178185619650424177630279465463772612992552976946395,1733320387077744306186111587550,5709649615977504316222460555713318558125954277,28272990814747075793692713187329701695729618109266682469376643198633809126,127330231016534485928524944908378083914772502953955789629203759001523264035819739604751593,3451222058932557346010191307196927626903451282803405331256906427569387,454590496815459948310566125,308303093296032159240262897,302264220284781501363098866,12549966920810892910292692235023741112599203933719722140554753911612651911051532772105752778544375,2436534410725430145565474788602,3819512132756706556,2416735833167861145145346495741,2525695107773648276458404779266,2416739461273719756116578145539,34240472021809630516485,26043881732822558899625518589285638,30911630250966687422592375340832008,308312981777792936201655561,34240327906621554660619,3763492480381300689674971223308,1897349295007214054685612026198694224499750936055020283217542785716433514192704781,270825064199759061132023055,37192960029468036306193,286545674791597047582168339,249913038346299138246847887147439756566,2436538038388332704989446870295,167502525477800362327216208234809529626,231610021605867615746807689542560533872189152310667322654857995886071819703580,460619628919076135833965855,696981374102832883205835612903788915725602,302267467019816075650635044,2416739461273719753907621893415,27156778182317086840105,222467293797830252358309162,421300393979502268076643087072589355663095109584576978801374172460,1897358344798392156031149259648526916425486193888436406892096160469374082154403117,2436525944407211570107343934766,2416739461273719729718365951279,1897363773767471243408752984170163482669697932193127589681735710943873439500768561,2436488466673677744489534297394,34978377824552296486195,411048357058066173695497525,28337333651061303842102,169497016617535866885980766130150708536,696981374102783355927101626065837685740857,16950613574683404086865992612748328347095569722,3763492480381300689674970961211,277154422952952319775224271699651990846,250569863037254002317148130494045099327,91546621250,3451292827480425895004340092168208504829726603260849476137506177455427,231612340916192411691700980588114943748808207283123339188471114057498576196934,631635856185396853927771860912690896704839,2535573241531253212169137591624,3723878398533656513547049145674,277153449228916991009379161167478527308,730407740523206884756173353980178480680405109604226391,2416745504574418062178744145240,30830530399283615123716574652306779,29856974723800044570495395517994332,24989077562165678022353925388539229,85080734083966908521169726188792747359,279289906678997778231399777,28272141500725815632995268519301605266878278810651591185437589780942984548,421287737797585362688082495785682369159984622959442755942580917607,37191933081186291553641,549962108708018707482251286044621739857258,277153449228916991009307096971806905711,36306615475246240863601,37783490024808610927987,658865095573719212305854200108931993081207,305890702469599640033039736,3060328028448395935792596391290,631635859755516942798992979050554796414331,3109852882245806566348700849532,26043881727984345999176293940336003,19148892559436573398894741836928388,2268127411667122595333709862277,2832520458062155433599218324871,696981374021624002115110838920198847862162,26043881727981984815934859117729176,528232676876037967151300539518014570506650566963033934208629347758,22392978635996709780170508754621872,4040787420632753455921579234738,1125473186273193690495435806302118689965776031868655030,3451253329947756928232680409614022205345843436053755433311886789481911,2416730997464618722024078579128,9612937585880030404177053209725538007038655396531092526527,64481527941968846306962201093099468943267087740358485071828425,7871280267449522012933440070197977930347961438644809700824,960849642022646730094657459984332922870753053791950300,309522645611320897482626527,1043087759546236374631801288919068785726822170040598383663858338793548678147912322776032515555,231612340808337814678319263294684419836578456646329745566247539024948826117611,83086567542028942857620764673105630702,1897351107019684411800885330122293640861040698766926287049483347680027640990176756,20771415992205584307080326826563061,83086567542028942857620764672300324342,1812557014286535394409430160888,140913016020254863531525712509391083003,421295974360472057022125005426462075384306890683073500810122270205,4107742508908418558,151546839986541444808985006911712138751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18287823271553602839713204766346701739314377728934870639670046570301429066851767282286877522110684131638041906557764247651169799025514271078846002041449209659873984330820633995607449382886994031422108050248457798997096997857915418205955171974318670896031825010483223028054505832122402423755528828581403917958361423444895593772548297900208357917955104495552462301669766628484901881934284823317576095336612269480503949302127948978568327850311938492063954232695895446205786971826550841864982799785220280474309516967945014673287198281310391206973323287125495111899348752833233157385187272532650643421220231735450357445342167102383771168691218849766406763954823396688203987667759430162641719485854951930129924878464543109518459878763282777206086608333114861971585752284933554510403918604207977281034237742963467506403877174094835632129413392890391424320308501872008015439507614466430146847267458584559550576344178704924314128563448307627971961327082137104187223033162496330736990591643659307840590282455609336098402884251771429857996177476539085802033747937470255529885597463391169783557198771047577389622513288796749755317080978168040099233740614111909968132007079131723261471312768074672194466375534783715574230417184055847900147602202762166826084037741021936794877826464238604026874254442194227733451336941035058537458085638846562013220602407117332644350449980668948817478789224602588649153019108640678196439298494932758538851907818529707710310072993846443505675611534635886774951539845262074313216149358130209935024559058061444915949013119970389405489388995364985211816949987218716834934920397484322825287996683677435028116056371630567611032859616663234608054402718917581189299564576557953134868684065220881036845305385383124943931633055655043827979497715258673435138576407652083995626336286324408674429947833478129668433184184787190640538241189676131156379875311654387331131109888950488364298966761294734651612251186342710779259950140172819467322564076414076694230930177446157747148172969850832803153353221736604039167867107346807483909005971751449742668567371271309817371250918972671760929269707808895846811697138849482124581261280809716267173100594288315401055309679201849265772817460966386109029552532506336854316765311063223362623654860316669267383852808903000580934327886243112253441933098378281812689097810581976406405392582031526882909801534635154087686073954878807052168616194004743643880989740044144159439624258927757295370208786760204156987157182519282612660738279787358525157984068474431689108158837985373139265096237516327216959446302884311624966350415416004329587948481174868292194321683391165376122950121692031008771175276606138426080969233275653685458190138448329771314934834238611908841230371941037828831300179895325893734340480495138947558912444939822988787690529213907520262156089280571745002156769578678598449713966516410803539545628555174424851723137558821575297379869407260888340427625783346349638087356244561639788481823540537105555849336759881523089722137891270935594418971872514971226585577050118544048894509193770228932101884496718978868895051811595320832419229620510574248965980611265261303788253365875522177696676807613911686408804631700340146365254266382663063107656832074915412753549125288559045939435099427237969740779300978501241227044493954045333226492532776845246610420186521843819772843389807510949132857259770156342457797867767007716986581302692851784434448409788972025682387595283040691577511255630489114862282507325974489367537954942177882002383292846557329179781387539187357682352212970692887450087241714539043755747137230146382132989961378279026848521577043577348396663630638491650599779265178123885202602811358330458739180692405311769286090481291976830526084623116805715500205410080233120824032796784207856096)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [117294962608750509785746279774885626529401279583748,2436553755900015493231129433617,28272653800602990093191516612122847899497024986110044532326221701883270678,375211801921356268766811286559560027611746343357826222532166915666,117295497826635274520820518875895566596467739039317,213351235726750660314082964266955478617,1822468997229237788991648175706,116930122716780278592142328245045078202223567017572,12550231740461230875371580729736074878568554391245286745848110105736456676012230248562090832795258,127329077423474575340727029439454881660990830664890684789785301776607618689456847904478846,295011108088942715088803458,8544917890190745384387859630234109010659056476646909584096375921097702599286288388513140227610251,2297837972314715717163786213047,2228552016921805903403476981433,2129479336930579128757231294138,85080734133499023252970383310096602812,3451241811214865746791241359961398336827790041796604621805320731530941,3179297212382709358786562660033,26043852017423993535940845318608589,1393966070788708982754093190063066702517971,1290433821931740635247129243353860323383001,1742328805202746914726490722023248508196573,421292157171473160078951860818869516580458652836309321239938635486,3451202312877869491537685670574193577843150516621607046775876986771167,1897352912184813494109261413526817507611884096217048250960262078263184358785390304,528257587603709859280612511817786178170109334742724926018857965301,117296746668365728027445969026952596973832979322659,2228535091960079097015898347319,187010051443368404739390832957666188354317252176791851549193649530825500950862432594696006,15543241092695581902543609822370030874202353487306133027715528509008435359583445620551,3238214515577323056784788579839109465644040934594390320717319763307183100012891897192922174765886586176158625890292438928,957901795807325358547257487773990633826614812850755481,309522645467177120492656538,5890277889422843153745570444458471980839340020439182666351487582057077287549665854204687563494007261929379827,5248089310307605198467899671989574269720662628252219386445162510859783590073620180632594797214447150529910777,217312897528704456305680502984213841278314392150572038319009139802211274541354104239515465241504235355578739561373038849167431679]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 463628507961951139727349794859387700743529741061180307505369859297723931514471187564917866830128246838318968716529979544317451806329324343508244326596232534062778247024303758714192643918008566946308058270249428279124163383031777005447588652548752871425488936747530564916089098223568974005182893174416284360937605973199619094442234159674996296363269847530479898163444655725079110852642791678152165633023425143579895080113571455013096183021748074981489170432555802764924945175252503846723498231926558818530010172139388697980996785476353141120283566976822089273678777219064595109328710690101399909843314824667620082261751431052981337001318936069264467838590284086538630168396934733296612566162363532707350389695036068504465029503950818452565294370023184210096826444228930706089935693468277453361844799071805958363171032071210833567593148531034113634647565635633790214000981827507487170979632025832739723570776170652700206424381575469526789094199090457463253223708924623345793805353186605915067986684425245658022851596260246811986130137137489281180515211396549556833019185342246632345717276865851827026147156485623650784061612021647682068173228607778932896406740307190346677384894754781525984273577540644824018622323800184713531358067039213087376087141585057953423530708842577863795315451741929710358357689244169138007038515998236699085498124260774088107125487342855255355666258135584394934524491484792788838253009795991786572468323773242187954840501011593748432624331295199490976863917797565182019464191143893052955835209235240829856048074525785950250954305082496092757027096122836043268568975934476460977545527805150118953479523432898929157121934954917298084962371103340928689398002461315836959342275187263174414576362325169213460301650079621670817734181111040006743540891706857232996656677193534258273552909328368727010449416844782055084011175026947243398947481097584354776262707882003777942451799980148447254524952437939861305782543156089287763450728648523342787596687554660737964387866306586531135847688125770670849143739112134817168807805010691897542465783928107864707821672075505678607572379460435692877925515589646646768769996444483485195080668584435339189322134748623212785916586295042766952537980798323575379666795046742194749916969188611569603285809444222885716659312756952275463567547793804890801650135284276960149445197449097635532398675040676020753293860687887879160771919643776635424315508770338633911212282497293360498303722674420651688735649710606698320251557076535558403026308250612317215455875138275734727238779013903663755010742265575143231062998236063605061953302886000418621187352791480058826535169666676021805429081004543478450768672796606961754223139060963516694589238017861605423671611485568480284138548870801339819970123083835150942782098521591962720034324098044730240854490071111299657908159784411425500918936230486562561594471584845248317917450520368608512170005639005181994501351803709)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28272761586082584593985434801999174129560193408127475597164694108907149385,159656302106389460274261796667553246616510132096358837102897595155245972320712145408858208,8544974928193032787060718239661625991954375112724327609755651532966897097724431883851879391664249,15543218847943172627908715407765677516547739490380151977335159582639775975714325502116,960849642022646730094414071069089102825665686776518823,37045314008291889780905,30587022593430725945529299947526315,374188634621758769891206512661565666526988418169379011,8544987155382183896130714139664000282576535887393758967669148274477284293026380641221741131503820,1043089252365989245132812464645857119740805659027729811093655375657358765056820256309492750553,8544917890190016609324132430659079502975430028132781292442353611901775290634810161034017123571999,573444380558488901850798901864432822020695092633445600841036087529672248680048109511274540509742387665210,2436495720228595432264582240571,28272990821329294595981951434568812724374872157180534196902865634390415686,2535609511667114962279704861005,8544987150408830063345894257562538309055322141736202786034317657218413491282081332234179749255516,27830807180367581661112800878708477804642275138350569394266783893980944745,41525705268014805379275611948864299793437618226286517772849938714914396532,2436553755900015486634059667829,1901697158710340292683254208886,28337495925805704812920,1388479677854690310573247434998737802336634,127330231031349539976711418021548558531763777201584872996299623067835134706338542868470229,127330048802391181857975708222475191259081914307049975890414068335593263237752821010897370,1045469735005132856422734188958398494513628,1039006226894888680765485906343426362413896771854276402869457086527427964374262460952185936383]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 136695931385943620429027854791060687855137504134294231536717418423409172821599672569326084036029907030176651301992771631087061296297244088724893412067027514872532653528012587190722449887404394882545170213763116321614323172443502587021189775264291985034337473449785097270086856503848843494249718503447544930364961507275924153506321841290581355091580307437076603347187693078823812422973720663166768588772755078100624669865707645433385427165966983251156298180374922409900927921529629770769667526094568786545621616060416490925825762616954616991890527618377798527081420510866817353922728803726532676580638078205768002553498257685801906598848477510276719107120863039436510521164800646100449452107201339775130402142779787065507092833851312895989251006106639478738739000853151168585981308304844060198509129044586046390960899284032866365324233919157323955542216211381297251732573772693600889093742132810688818295918856907969962881882345911876990710714734254889219171081234940551887810588326865670437421066108797217042887508392668330057984477345191842604070723303414295865200997313604503806380311446469891821717232656194560825126168149707476349432202005740132600048509580073928121412323810443167647689188196529404926087741221218188460234294326353145907320218543277183865758462684046278775934754654562345951237387942264379690834931623160173431412924233001308651184687409215952951848930900094191577203787717505387371402744483334898402462926674830941722231416742196709345253235628893065606177653860962076089127221088213335198016239932276246782598376272083537793176553342827864693961371857302182758071382920158003418948892362385449277117687993737101077417209975936932800036403331022084165273381307800976006694392909391380904356509253696388425996643882193172616056324766257989612125742558217413096045474193326376996025318204094289060932295288515858433410548151246419363774232045961236071002633179393358240564039532583997137701988875773235148928986773361589107186525942604899563715350201421900013327832591235887020353532899956685339237704397530379044363690455967638225120378263757444493888028420655308142717428683453936906576870730215932748230427974543342316914669332277415251399296841923592589030597590594745841939799576265551884493918972586550780212641282874792763984898684862043484200022076811037681284092613060871195702607560040512897663086256452538290313366462323700115650159682117074046477748330740146817259787804528137439932015689860580525607842169994004909573489550826555327877509849585268144969626449982115106827970969722471335746113737614566577352986589961551023292626183039520598595263326998603510456388966558219224268343013660431473903947326516654923462700555640339590604430075002007216089928433940289581777245480334397141592627464541412362240120766482238494173924273066243058392533716398247869)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2297896001934901052658784934400,272041074704264614342400515,127330230927585350916885150911759080757358614114532040549135280754318700371420520553355795,127330230927588972622138050077357016804046316921607732073345296783704373735211633145256471,8544987150408830107810056635119898900355600987023435562249004400043537898614591432012026235755040,295012731672674566862412324,363695078193263435866044619756281837931780866333186360434687908399,29856974723800044570495395249560144,15543218847943172627908715407765677516547739490380151977335153537862995845994190445362,2069121502376488532262019579972065099389747,4120019211104978201514768898868,32911838036754411625308,127330048802350470167828196620416430215559081637579818098091414587141011527552510515452789,25475914766627096899847911732517757,15543218846133921233570710528336219205781752200679647751128822239231560083308494691244,1043087759789062554657485542348836909595187444688183000070598374378262967741904467594604157903,1043087759788855051614848586725970932735052547952612540221564626208531396278253805544986876916,70000434611757324591601403819308040111279695399602731075011385659131812976227224821649466112166829055]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 438347034761891060561309937416025929923863690024486240272305328262599999847901387736932380611485863102691969443750798969197301776262546551945035220469682171875349206649540002650785331956941248165817277746871203865629264522444153534083221458091832534769386984900497780814647646238060061364017817037108180617383815461682533754217115833699104251015440562824012829691639071477080516394752832143971826512386004597718000498349030763840276082093437695885522440772909479104815820904047954689902085931293642591638220795838844526184874929253916650746496050302259191418078453262603776854472857667106761153628412298781432877096943014192661170826054263390472214653097671378603719622359874549566439243996942802749211402192953899570704920232060258885363797568485339770956405036569266867282206594376165009238276313434445399902757457187750992353166816564293747291429871767056103452620084380351945873988840649684263523665272569771232931063064553596498482415841712957680352646254755026798513200272981905072126113080735226676819771468239397563841866801381497371845711687295896931978046480594016072668263630056267507709346121024610156807117900635921557766663541836882597358404136703189116731090085657149872540748258284008689834245254339447729588542787819055443885643542677720022521504115669279414059863031749462215969860799147515742658419811010588237249944569699264784587567234800353954850642128994013925591530034220070490532317810275272722107933113464519863648399089641494314422815828055280753394883345276599131199962528009244512792564232498075887412828075059816949872322569221546831198205339271196322722480833712231575067712726997723105792037620060964358812677202712087554164965765163807016751302453774458567629194738758234247769701233566136478858125303028754725701600205580361476352521285279300323205710292181084004514510991550906754120615624035731977878439843730999734127842118937600182991580019510743777665930527331465613581509544236560069993221143190666106762405412310973967692937223682947736369883140890621211957899700052757089197364411332740704617138027171237877427030170349932449655555452766404473790620751556092722659086606563056626180570791029192496967694635814484663112969243228245819494404052180835715968266687353122226549221600785922842219839074260709139653562886236528330050032589380651627017087850260394995187911093264500225007970883352087970595199346369426358730674280982252649295585757574000199767312010116590465174547586401988869270925458401135728344824987900878247458355627201807938501877569423325896308054624030790057737537338822718222825750490707309077145153071298309300020855657577455593860650786259367490603538939828547080460085347620445986902640474078109316223641740410557974621561690509337415433173641491809302767834000525163805651730219141101859017690039293500459736615945878911254428994464816772746754925416716700914)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2337507670653596706381431479310,231612340808349334817158555995969780162818450441096557927520521561569702091795,295010370201160965587344404,2228552016921805888008971623450,1897358344135595315921971209397244835833529487598948766029468587731030567038655515,85080409585200949090504828480282991652,1897365582024313064930263111299521181219206476771206180831738727096546845174766846,309522645467177110828195072,37487080986365644447008,28272882978252621215058022551522218780091442656941792563766584411791203618,231608254516120531025535165994332048207115915517117891201844679005559185644836,36455018197933184130342,170161630486608799879138127471799377194,51428074437366421925517391529034718974164029941473613285072172,34831632655242214120750,2436495720228595419067758452037,28272990821331705910297674561502877461021117864974004397687430573169483087,168831266131175541692867213699493436759,3138925054501084968791606099214748248378703483055814942055,19960198830173565211160217058778474,277154422952952319775224271699652517228,85080734133484510830472721128719031662,27009258248725089688944,5492919024850668474311274609979789103777217582824208997763,5591214255420663271657743030558241445002990130184964283780,2582552817688751676899486876345079395361638905911132587277032389794473749546773127817898785639565351802710799592717720986,19310735832795505179639968688545179,14814614254603844610033042031183296099625680062657158914112265247554231133955419577780,299846663739403243264679349,10616396190866612196169767414597510281559580089,1043080796656461285780986604148143948757339523293676648913843323103572766482272069409290788301,8544917890190562984950070916960275601837812065742911528789431181549471853351454811430124491054557,417994920411599871539372561052836038557736870889058688420797160939,780531672677869494781708916664822039491089471060189297420001583398195043714382357391849906940178439215656576317763975528373201982990893413768703]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 24629267308585387428111930727673605773575304328975612463591344080164284138442092273908113921952157158699090897608209874051647781289918119577348662606914801565860722933598531381755404706663637823126542855375305089721974840314389459201573013824334045872591109342208891845316515223359895846163212616094598726578896963450488027892079505900215308977204513663579365897879954966240300763879584345188168468312177392360448521120060164582588353019630711482199131807864829977496102867114912358589292421879462836857588567066925620897775287869891645207960243603463339335607072109940469393333539869137289208933999136875181189378840944291309870778673365357731046740786926474139819600812107986495530071621079669663214381229695058581528894225165508442908643082946434460151363347561488651064511367655221548912966947114307005279738905436758416122986201435102275953324148182471945377761662163430245318242797960701788550181874973291238075125076076915500158123031570189088050908647620992295413446121634268269534838748434129871366934421895586929243112523369176928961164664459455358972471340430839589775612658867398055474914474527451659138461942144761689561925820727455911154183726822725273112946299800015298994568615372287502780129402755214594351601833952794741778152118981349540552642337438597605894015161855472295060601737934247707348649495606177213906962685274659899009799391189209843120123682670102791140800852635879074774066548800896597420308413190553481922571640180271552981935822330969956776359781401094809373815317595673175593973747001550288912996160054413034272498765681352666825116153789919610930186660915243605935008403776803410598805161242136305665591434971417525102292628667674940257613332426905732979047104676620556123255730932735875419945615502241084261620612194038062364967491622928792952698798167727759430682108402568236154136256422176933747573505123379641889770399901398875469808888206662505081744586039996104770253674374048957620638497523684895026653843561978917695448059902455150061939708672901100948569555593026330240947464393244396369620325181172927576874647329570385673044212422633591988329661444285259668669968535819548630988897051829460581921216237888400359529458206418063548182627121776557538498308644750358057374825910673105800278445989354085441877978968196703760547611857207768483777024738308455778912910108052153635112429176982658793686254099645722783052294548465292653215166138356123456819393168824506492409824621371520932409970503246339717260284951488735603260546847139504071006791733147025486390371730404524588062434196108868819354621465233570852358916360839961930814570560988551016412487239404388541802059312655071121668663257556960740857932040105612517782735747528282456660892037510749834927134451901035409169349737803363560474695093116195566832343546949879063021159078035630984552863140682598061022614922087574907461598972410238743886397893873690617801595161188)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28272869493342773967780495229356378220555039694176402519984723139384221207,28189921929233952087649,297428959638095568348847736,2357267556533577324573147831929,25962752021863400093072131648691834,2535573241531235197771433549524,295010370201167567220514610,25962752060549764262578405214035769,276876482834883922386100028,696981374102832883206426034821534257520445,696981374102832883207163850541287111139135,231612009524452278433870008703554831691797665621485129496061856335027691069314,3109856503562993133419739553667,27156489905753658498950,168822178809387606603971444087015481224,1990819170132204683243821604745,10142403264407387126731452154552202,295009779833293012843765643,85080734113695610434880810926968807310,85080734133492979066594167933251493780,1897345678823412161076335682738977384560927317668836394653986401659343301571420055,2416720116099134423836301369240,85080734113695610434880810926969331611,2268172147088005049414071230367,2476177510334664067738701995936,276876482852898333780484001,3050424501049752422387882270626,502932032605588156948684707,25475944474770040373656479777922980,2693894148418124077380078542759,231609800642101945447601312190924864466848520302942494535268504060223733276586,4209143638755366494642367700907,34481304692310739782954165007097772,229723062631075845329592237,36602375944750834130863,3451189148037819291137117739172559236517158689881458358524653675650992,2436487257009826217531498340274,3050424501049698372593137065908,3050424501049698372587767832503,18243686561005654557808087485114705637470838716,1065681701128784267321395332142932783121537472054206403,85080734004727866412416634278225387461,696981373615975756849193685345395262070727,3423140386208718793,3451289533056641495266261188651577732891368158896779164965358150262731,3763488853161210035830299434957,10323273131373531958878941419881065943535282471914682130388,3451251684643919665163588004440249805524991377933705281500171652734933,261155133526676654541414359,3451282950837446812337379224396680487525748652437355313300368111607768,162184639830034395465161396604795723739,2535609513438380730910772797404,67798741600669224645452894423341998046,5709622410003500568644954679645956426829537247,2227012519653604516969650643044061765902304,3451282953649784549219843085046705640486288208467610358014851868434403,30506011840789780536712614946054116,30506011840789780536712617361973221,3451268142502051416185189266222256184896460160716563768960475284807654,35273525729731649314791,295009779797257610433044457,631635859755516942799583184777927449518060,3050435381382074904257051631597,3060260319746997381907152773102,28558900518836120726619945607929839,28272141500725815632995268519301605265548563987508907610921755654143516656,3451189148037819258209851002498308194232307587800679988613934180900850,308303093296051953671118835,44214974365898902536844484252674918008472383725557,276876482852898334854225910,2416735833167915194939288625143,44214974365894249751705042562472903095274088570874,2535609513438380717724418383867,308303093242002159461769212,44215732678345280053611796725039301267307276476415]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 95669861553063165837805008215108346055806060103195985376199650691725544969640828563659272764245858171275050965696090656341018255562380908918393979435489965514911093953518347692311535122973412670199785366759334693082282739984931867152196801316356470256993773866809348751710389401618086741066963428652511345362710732326482548204555442192358425064173417590690904357638703181682530958062379090535855977901389700129095987047236069165897647658092094274449425573068219866490646931891752383793832092823244229148342605792238646755211382820952413351471093782850589392154005794171726059770755547454323701347243373465295313161606258527254199228710748501936495480568189788868319401902587105329821087007023524733031255920224717404070975018984627772823905734573264179268587832736498469340405867522910823625304030782511730806184160341793394453591035944732615097112203350661118537927345876203255774699715994723990401197974755824016473629640965418494994837177221859655353938234464736796642051572196039851394634982809323366804667221201581610314126086453044919908360356007257405077957587217554893383709008462394350799351157299324362422428990840663282950755116215743449764284138873275500641713926991196010850786574500679733440380815540132113318242178375111975222234186006587375175544796661954940264041490327656479287608191876142842936018448479509421800153099383465420345174748208381942143712994462179130340763192535509337589331940652525576923523150633142612072327428141780284274288609674382505136307393084515758069537222535756128901137336921988610239069392946293384215030186495547283195621462578075768806131241794901102141344120458058746805195521641660152621925390146190173796107360570311642349330126122168372751210331644449807995253504692120898336261104232586639738430842671728439905351491705911565151818253465547153051554281487461226995603271514774228509703340780622383271135974837808255440651375941330180673995233369076382276435864897054175370245256007247336747455244816175477953689179881152801670343128291495739877947344111792604027517134871778449322814957900831089107983165587782095189998835904759495288255606627092860355670177164575314540773468579367216791776047055004579799102631121476191582348637056083720759655664864167635887796688939891183624670375194123596741894653040751880771156724348089914788049403537803910762120502279100046266569258263432392500630941711921411506061772276659503997035740632795514572720386708483637572320937139493960093063693475539118118653118126530922015202786506004945539308456925002558272988017879211730692389886392457670178004044560018263467456013923092362093037123948457070838442709136941542807409092950174038662025156005915468390359412412033967228559536369685374900255375914753827764377715805922008357769254252736084101919586027397710021041559050942845355090267249883637297759228973842323717422549831684927926034348791588470047708383323432942842682016626588290128161508780133032941376711942143375355040875061886892966545414579114853636763641485896147403712648512610804457840320298062503639362041234681832492198738667686563014073863697299569440552462899310302116525476833306595051661520047599408797764)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [64481527938966921497869624522338571712732813491945415402266638,3050406367162404153156858978319,231611678348552994231629620958690821931405356593466210539192542022432277831697,671437375683057604647930438034640251926948766224063353494144983063,3050387024349290319090063024152,36306507388855183974426,2436557382677474330519436206107,479958309151519384916860956,421299188604293653930993113180653351783184114950753644518426714151,302264220284781517201023016,3451291182378069038345852506715531172226246731558461137195883375796267,3451282953047182782622721687040748232914322470480887628359347761225773,188755243625473333767035448267299758126,421299188334640289618092976285580967447131722840660370215543414836,35049241881443712377145271124762678,2228552016921805903403476590648,282916093842033505268506681,36158464879360094445628,295005647204103770776641597,257528356446190115056558144,16414045439516299805913073099222574590314291269,227304768017763046341255239,3723878398533872664338930376777,37783490022612004642892,67797524626382444011397843746247811150,213351479115647768475856320331592933455,213351479115658648808232851994165289040,3763492480380868238557358760017,19959713518990767974763075358466131,3179184781248305345582339825751,231611125979656081617270129057834258576059271541861197064228418507688654577755,478752777568851908727480413,33832128924828120125821589575049311,1260165177169609706096111527340017896493736958324056161,223678285904993688700592226,3644650234838800546445638770788,3451189148037819291137117515996310580326127170455813336206947673743487,2268149173217337386396398395528,243021246520722781740605578,1822468997524277513199124160655,1822468997524277513190264512657,83085918296900550559280459308161867925,124241020251881724878482384709882280823702773997721,26287240907278158120146515670474906,3723878398533818623346989605019,3723878398533818590357076353180,33797822254624552362144,276871759909884328860098721,10142403264407387631143408124043428,20284826335851861729320266833141925,37634654943364911505602,28272950305708852791311378700599158859564034073192362265829521953357865208,924931777783629687219590047155542843048823326352023820,213351479155282402505389974711704527121,227305210955804592599900446,25475914764209097524518883861438755,307095494705147545384427812,37192960029470452228391,3050406367162404153155515982121,231607150074938781509688150647111910464486798503697086741564633635365615739178,37192671700111677235501,307104350277216630478774574,51426725805369306924104126733173308294846008129418578959442224,3927605124642087217,421295974385000965142038988227725071426683891806657810200884846899,33649113238778796220724,2446390774371855366674133655862,3451189148037819258209851002449304210325702986772271785626108857590071,47815762257045511872824,28272869506508619188043886951472329887337183216363941674610506910238417209,3763492480381030368143943835962,276876482798848542256013627,295004614078322860752019772,297430878387744801109090621,276871021877967608932835646,2535609513881102575493447622975,3763492480381156468933510472001,259946208121428378947199300,279289021235282238562312517,302264662988605082016063814,454574999820965605759787335,411053227052551430178742602,10385831779219303918541490603073867,2337507670653596717376547758412,4209143639198070324804252410189,3723869935610413561351290265934,28272707720497329245667270276987794422133497213323891129041689044573397327,3723878398533908750318340186448,2990941722028486155076035453265,3763488853161210071018967540050,10385752507535460148077245159088469,10142403264405025943483418114040152,9817805478959668766838805465538905,33832327020622881016240913838645594,10385792185693475230774514389131611,33832128924828120053757393903427932,20608176124192823071773857920721245,28272680742444085137646644554556257869488344763533112832878856843682029918,10385831800987052239343518724268383,10385831800987052239343518724792672,19797929666752245540180834546458977,15543241090883900904737348179732176723973683775511467341202430078013598152680543789410,83086648750910034172654521025814077795,80427868112026271033429461185101341028,59819560017913150879960194246011724135,249922448552422045979533735536020300136,2047375332365407684828060050250197219025257,117291216067192362033103259118331719844494982717802,15416443847322498311695915800863084,231609469533551510039856637971419830999580745705400014313426519389520610632047,3451289533659439436258390142022129268344799269567771388141461050925425,308312981777799533271425416,85075865770822369042751486915555172786,2535609513881102575485661979087,1881890118967272017599482241488,307104349142302923820147155,24340129601038762807410173771129300,5174388183709379775396762613970846725576991189,3451291179766843780231928348344816359880509666075486915052521475449302,28272586346428846331275847411079123602412275037444292212065039131049992663,430393531643407235837731289,19797890041790804217986280237179356,696941492394576847198220270884223137620445,2476177510334213606610425717215,28337333719248204767716,1350389322679107626046644106750268573065708,28336937351888429031918,296213834703536110908842480,1851340786573205404646491160354512563905010,1897358344135608800834630598258213528788178978746798309262976502330347351086375413,28272478506642177679676811800685768611738045722926730016579868175204000248,253901135869125508853244411,2525695107773648283055474549244,2525695110135119790055116448253,26566049920814459691519]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 58041331378216399563955302383246339872964997749871532387068502884175911690780214127969753341500895669676577260473198600410100079726678107019011594269055949336415441069537996334159441989124091913898447903359182217001779381154630045419779913826925296184115837157371853369127806086350012418479477760714743229993358918092781920508229484534095369508301778770450069246915926061851414310657578978587694680787545202442986486207106679501420439721116854891831470329227978883059167390918328684284230006107411276764979145180428852713151534507760668074989850090455860616564210416916682449343083160462186663148903605229257172086946054317271552471889870542035826829789888676272254707160611880199939152415343393771836994071744244410380812628072732932220097120138393412729588989184375267061781532966473915844151278841393027572874947883574415617868295979293265158953674204261941452864594132374170892474141953788097402521766851288884461868524085597981864331105626050284667236185892362476343229427529134604247853128080515006566760817040265181860226538926684581056567834161172302226361471449603469072995390096557702608568624466412071515579800359207556923575396505884242764531383939533635333737387226089172869304964560209939743511546618926613652928265304585839899194470574437037491843768105497438857811542461537787155891522484247917310913980200069495321810964433337272119819138802926342617743603619501745097432428840871918710453021223635615902827233150320427752067677251647745394665060530975464470307986376643801339649176415241156704555122948243095997595812455324123675474515209225998977593514803637657173365255168887906344356751327995154902359113320859885777525714213037232549615313263793679484902448511237151215825497159325229344680667599702549335713046853223040689896481805949402057417507598556303093838670427357892594855512163232270942268291550768662483129823481657721668931036869681304929346467404031675969450139994870184842353694945040251785056643920865844782930757860193128106965077739058463386117157033550693851457615075835145173839577310976101161816958578806215331509403339974143516640741629925674879365342648066915138740150717486586421344301386077084435265067993246455245492943555618489165584475663349080110597915793194309519862345082671991017069265901817170860926919999888678482887732702508641589747195915574129998448933253146871402602497095641090337357554611688169062193626382280279420714381525827878286204817350333191029373857866547445156461172810268495424685928567167271604707432403929270109875676428279627564069529844806810422302562910439290248391176822182205366439845336215280449101206411638099497285657922055194886105298249306556673548514074215822662159021510551642836707659217657943923687453008169354359053611952642756635991382403261670599294543692928981947220582503876468655740555130251705381818316376621787185194762214156203507374610630584396118416688467454110676802095574663076897283094578899338482881502094021355665657747316065836878096655924532725060020486126784368390993336204766908748022718286093242614926886919143383991188549659978958932141056291716215533291116155339396010554334216532782789635329919708887581702848926084093631682895119656297496759067270137416104780261812665298431706165906531530823385609895519884793862338941144595326784971709005532587587421782214927154018009671402525006803188817857866904440679336217755894407587562101042602034140602564156724735385931461)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309522645611292308568744451,309522350535486500937540101,3763492480381246611295070233094,631635859755516942799583328910709858902537,309522645737434879845343754,3050424501049752422387882271243,4107678716832424461,28337441823233595449871,3819448340680712721,307100807313386580942823956,270825949751560991858008598,23319422911065019687448,275666374730075200696230425,231607150074938781509688150647112044268957989687435935955874269525534651621914,2139381647728746745968543932957,24339961183164980852353369560457759,28272909915159613288879012134768398335577324724719271965466093685189288485,2535609513438380717723344642598,696981374102783361971730724138983559176744,297422760703314519340655146,1822452069906255648387078726188,225993748123297664182642430146966757933,279289021235262444668559919,3496097423040212474247213228597,279811905220486822755186775288039219767,3842681952546502449131768652344,2228553225699799361664819274297,2079960525695456534581293457979,305895130102515090966094398,4278471909355921905637561999968,3763488853013491886679827849884,309522350427345129734840990,766317930897612966269610344531916614932916183834665666,309522350283199155333407427,469075615591746287521899204,29856974723799454220641849069544135,3050464403865959071168912335560,3723878398533872686337485447882,2535609513881102575481635447499,3109815400085126236027799544524,3119687488328099291270843736781,309522645737434884141359822,29856974723799454220597860818658000,3525789855851890215112350802643,34805823222997214465552374582715093,1531978380609461171591507769683168906300168079315968863864650298176996879355415490598396895958,1897329391916687164257065828938189358966573904654923144128045925294479868870927065,257529536695491077269889755,30505942506474107692912768907485916,1897311298960964644500791967280440663433522788844986523433307038999666341655487197,5298050807832898305010736436125556195278733874260388215667922129003230,5405890594501500864189404496473634717973282451950550505592336570000095,5459810487835802143778738526647673979320556740795631650554543790498528,5338490727833624264702736958756085641289645190310227199516814763008737,5244130914498597025421402405951516933931915184831335195832952127136482,5298050807832898305010736436125556195279189473676416340795159347634915,5513730381170103423368072556821713240667831029640712795516751010996964,5351970701167199584600070466299595456626008163105469360630129349501669,19489294636438305707305353044839759300389904326256203929910553621844228254109834355430,209388625302681264569783676958009392186864166681270305233577891686203665016977037715514089,3031252380862857524228447434510214138791035993280510672513954142343395893699617514,1897311298960964644500791967280440663611950528505038967180912867882512022889439979,3031252380862857524228447434510214138791035993283836997596100550900802077942031085,127326405927634717636611996024515542342431150003726915860107267914097317789572430502699758,1897311298960964644500791967280440663612015870695667236743460521040331908495647473,651671231425002961999845820160655147847503343832732942709017715442,1897311298960964644500791967280440663433517347650672674554123710805290661032633075,1897311298960964644500791967292416208340553841587644671845879727929694408472208116,37340209683285479629559,295009779797226828402893561,430406665797251917004546810,231610021201419046384052048082724358910005248311995608799557581047785664815867,3050387024349344368883466543869,308303093241988962637882110,28272141500725815608475339865447307304576731548049087756590104006691136258,14848506667860637198618251117601542,30505942512520507732433790361707272,1897311298960964644500791967280440663433539127051383491557247657024136800955998987,25962752079892577376419072032875276,32765309057824266593041,2416686261453242200233012405010,19878583880573357099700322149081880,2228553225847157128277437031195,249905248999749882156749770228532814621,2416724952245188803124070228766,213351479115639299944514897552012354366,309522645683327902709424959,43843343983961698997043777259926285980680258872169678032440696109132882753,28272990780185252812680078911930532730750981218854637083182283916320351043,309522645737393088470426437,27156904261108635738952,3451282953047182782622721687040749562467024975941158636751348729029454,231609027349945109145811741991560180550966009404728889006791963886272450667343,3977013421142516955072052696861594292270513797555900164093845226791760,14006403419806988611851313529730850123810415441,231605383173947527772827987968504963383078080900531511401647517084183738884948,31436566948994058134359,1897311298960964644500791967280440662630554391603388262214317273301338088800396121,5500250407836528103470739049278206084598904591437866184303982937547610,1822452069758609631605758141275,231605383173945879455663081944875025432191195006287681363461924174112984605554,2337507670653596706383847400307,37635645818847963882356,1881890116753464543982989550454,304682955638128525574447991,28272990799931307500534551417567144577758142122501570187311486733202662269,25962752060549764262578406019605375,33059303885337755952002,3763492480381408787072150283139,653316735982324168042000789343212336013917012097943725888386507653,1881890118967272017603240436614,1897311299181887950504232977475294001398122715196614806937114816472035248647349137,3451292827078053817900817435215625605363104757416570184557086043972502,304675872088404208220152727,186099789925761307277362402777020769177,227305063381841007807865754,1897311298960964644500791967280440662898163333985755739915164334616244434984117148,15542774162898026090530676551477608459453555109149901510970314334369754613499999724445,307089591692989752648967070,14848506675116554993028465839350687,31436548934595548849057,256314707179021970903442338,1604554069186609504699092345763,1897360154601413890379147958722345216013448692577151316517155471610663959098991527,5709671416650406791040807536913847425306731434,18094048757777163173572500498162603,15543196610438481195902030629065897761397838980833104359643303948786803770295756170162,307092838319823579690935221,3451189148037819258210947351744647393036589073556103252755029194875830,421298584727478792726305602703113694055590812601880664278205637560,31436548886215157982139,22716853391916786698027702912459708,153191099588375374006225482917016780129838827901086593374978268919089792826141172580950984,3763492480381156550302202995657,20122368936631224314107737525560266,257528356446190115055903691,28272653800599776020931594951823453374371786046792617685717909302322570190,3451243450491802521688739187991834334791286266788328797115520585737170,297422760919513692418057172,2416724952245188803117626336213,2525653999425120277486674518998,37783526016212301489112,301053965632928879660016603,28272896385815920347187404215386481637138178615080061088912590201226175459,3451202312877869491537685492179123683957886261827648024032500092675044,3763488853013203656303675614181,37635303532075701674984,28272990826266009135207090073026203280998565438765815243796767980528247791,231609579786253404548830961450829206802667618704421996071982353587868118983665,3451282950636898315877505544836473762164750591432272636814933196448755,35126762546024131372020,31731696813386354172917,305885979562621032960140278,27747164064665387049975,33208012896797813875704,287751354254497071139169273,308307963849053923833488378,308310325320560923475387387,305890112173789270858408956,2535609513881066546688106079229,308303093242002159461671934,425564321925098646422987775]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 20939161978446982064572933888280121303823034750910737367681956447578278344361028041246667459498380742827994465373829213908283530368727137271277619762406493704199802691198554733353768892394747898571903947097844047536889423116861496785485350580654876581455381628516244093581187936623901198758033968316459824583530669047989191090055807842838195987053995502591729725383625963413157301254210093527750266682725616574223724214541296223302316770456565158941844933416171388445299395575656136231710279059450585396063451921564840428656644859527675468367809216589923059919581086558464254041719569346923278647265203887430590072956327568827607899918192228532376631732567745937305401811206615955354876127684047531683619789455675860681506649400883954716043409916796216255870783617830925508881795065498993989346886545367765448836765956590957685249684202634745361553295831544219938660039030269125468601616501622313073812003369081461347545699595444648439752020855300662562570800752157223730960444677822116988229393391038215370228463989829061159454968861493871362798352744750283334310191721859800887217227669151108032795565460836339966933747888378256520245667583979603058101225274125278505937410697241853918564566884659135808753180720637114556229560952382141694908850910307089784261302300854973544732500035203968283019133467287229376606925695607469469135659563649769163053138055795880802990400751880706554885277193581941967318815706195114882968989768717755845832338735734874012819919445951108935276313434964661926029061429491555361987290182873578144941344115932915225727127203325852750220331001809882640458277960273988058350278366938435124541867105360138764959738099084197568680791019044270639939201292175808136539298421571196887265452155112825692785607517557757518492093806147160586347916537599908726841086714360876842688462141665024552281539309198909115610865768990198979292962971068785335830019580246543523382938976232361295137922842492615043030823036410396044000944869816164843694632175537459245405413467579958512201309139069976804804928816547882937659368784084833120965059057968544726437329564908171154754235755794052160053177147056938546200369186776031226704162662745128348320656427548587011726382157989026614747035445521766413077626251226799585379101899124787509754904877512557401952029415615039724653125816468242547161252334046431329576859143174515525092244675425996997868213708106651769768587955959116602936557273541626182635078989189562569163503132361293782588280075981834177430271548404474880653821413255935455727581114406907419949201923824644231663221398558977400746384807127296828018212096636419482254012659939063930272002367011584585609646599553767015035325510169257633525596077383760960566483161542088714234812289728154361730481015856408947058514752284937849099291142649701576649782052415758646600528378184984245558345806831641381484814684258481427218673017134758554429287582152863190065763379570595523314867092603784636981258954738873267377542681593357346630883367233239980435162300288029318010181471211821160666859167675673126330264988217945303758765127616931970198935397731783750311629354370160553485591114957507680079486965849510595498515333300382408073508620090556760647624572142097480609912535656760291631207389187720281951676352429206838145604310998211260637748425298494944014184656828716208561839770652226593170871691340041222448368270870304460957496330462195138484927302887431349300672374098565296294811483114902126828753061123120889058099960574440613666122437264309461545182090711253124132505643685449672554404961878895124186213429373096530075488269903870608187150717356771897960974418)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28272653782501636297464716973978174658528762038967654659346319108581270528,231611125993116308695633617951442081150900754241542616002670151980334104093697,3723869934872273547237672100867,3451189148037819288143962162775291834788892660500045706375516566332420,3451292822257239685123846608589739328339607046329646920166508345074693,85080490189922562566457277885816677383,10142413177600879592782470374499336,370025925398298037625542899720485124364138141082950499604274006706466383406089,7302192384999163925776390898787338,83086648701388798739528118722262115339,26043881727983312981501561618965516,8276074915343750101992632363328525,257528946796050270118880270,71786750255154611560057517348058440719,28272141500725815363240122307724002127953026734165976728884162372701463568,2290135962140339026575995462619743616992065644728552851820272285545812805197964306,680645826567266807663659115866879775745043,421294366735803944844434952745163126318469290283088172078570316821,421299789931011986603012363621579744230080217973208315410621703250,2282725268429150790068886919573199452770597318702388247326315716382811313806713940,19489294636438305707305353044790704472919854163134776650821915607295678556109910778967,221259253493999756571616345,2268149173217337386396398953562,1897311298960964644500791967280440662898299447598274116315832858624661469591184478,10385831787681784655843894825722979,19797979183146072394007623774643300,307095494651093337557869669,5709671415985387303434368606771769558005458025,1897311298960964644500791967280440663612015875348289819778532531736566052973388906,276871759891869938404861035,3109852884902137712962876286060,79097828780239495008063209820724012141,2179039251643550627919248893038,1822452069758681695797402313839,1383059085762816113497197469761749139235957,3723878398533872721526152504439,295011107998866309462500472,2525657627235740884918936085625,276868955662447781113242747,421298986461989857107874603550174945538674516052845881427685188738,308310325320560923475485828,276871759909884330202276997,295005647204103772118819976,259947093583189105867465867,1901671768758992858288108643472,232139437972214075796956317,231605383173945879455663081943413166923020168304592403687569259282746212230305,222469359995307095705199838,162184639830051321607119529142525273375,3451263196546490385145826809139546375760611455683626003977347647579441,2416686261896018120986900145458,2416686261748444148607893677363,28272842526811075677108591713078118600410313298364618246584140850347287861,307095494705147546458170679,2109692848188682590625582425455,2139382855178826843498389611889,1897368296564484493945982596199212126171139619875333757780389237252599407380440471,231612340188191568214695181647406006431563738635606980069056149318041884599705,421289344833724303166221373557021934076880740676186903715297797530,3451243450491802524687010243001977336782976708734448429682157000500641,1822441189131085194763027260845,28272896385815518490064718461565531630301764129376669495288287678491436475,421287737797585358668060897980884727574701079590653059476588242368,257528946796050267701945794,24340010752750362510993420037793220,1938410545323262848902126572510722506499525,307095495119478711100679622,231610684254406618259221962839073104361113621353463017482637235252243828483562,275663423809487351804896748,369432291292162628823848847278675157929683902905246626862227445840227565122906983635088907162570411514225188117227007]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 100049790831486296822998040461132444227806702108022198758610295498482007634294530471978965061421055895721560598816667244465920224658193961532399534732677630231231783487342211168010692455109923465214714408811026586548240242270967375275667773199828907857089168025388078529918846199390727080109608941865510492508747876356995815783356826319804890640016622164738378922073276939402523853211797355416888368116803137962395008849990054086791023925893288866548917498265637380219571999995518414436075331954918487842339179208386572816793261379542184416497740839855161611835332796256100126781545989792472687374753391161405044722830568339789732073437465193664635542165496881973207376813321932018838008648400572520133438984496206677295710313656156766700740827101562258587757974847603811940083773703196695202132135868127184652146200109056470888563779651780346260280800791911471282253366051142635237023640036887846761253924196908406369434917016666197795297318213384655991043298195990262164737363204056967953165926304914615443765000128200528284932131250079133665508467769414218949897620018712251275281267004834888817327249896002074979371203286880247789608794404366574874363801149188064912114253687852134008291767686780441051326994007304998296705899950233573790622729293249341210703732257530717296195192033680202788612764835629744674279797959524843697444369629188172334408094417714723010562642864498950192629140320536605039462097985832272703550253120915408693784656786914520803401120349584173402308347448137086248577965280373739358948733285013079614359647557440102770084248802967735811642700941897115239433426692000829472869717686359953312040165320683608132032481178338686830720092276122946055023904608308936314299131749491539636514802562663122864076912252089286236487546892039865940206531020216396738641183902685202850306806619994206820767095187485045972523626584826846120564253750156604052563169903824261652528014101274763537684143464945502148977781269318586370066085533076062452562957504865490094753925606112235293989366150593375613834771563804824230890950865213712619580824791101226629086820166591609378977251420869056318998036137826689506687008623992959128458218641141264805987557168099888450359821260502103207017083826848614352519216869857008805138425255613714566966467209049235024590729897533186108812617322997720070810387778278018762469315013721033976172821092567826157015281891536979592787929997262272660261894149046561455711113043857750425820022916774325170596663229913579434902379986268658545555071607805843976758171564364993348253770197934418588390834153292272948352679775253764317611242755974166552788934054303673814887605434259861014907418222146436268540967462712367806036165071084408952812994024873423427540259866910387496833351744165225019545047797877887976919020525071585585374292614542664893647955304961275529991563336081884105794488028527185696490512675525759547526649059435411778054628284401158746962712593182638960431057494909739433179142385813951804810098529555140752129656882576326038575760838631563279582464314549602727324313478540784806058872911896237755655983259423136860841316150571286896478872516745922777030)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2416730996874286876269943760438,2416739461273719729719708132919,24340525741858417895026015740536376,19797533476369583633679354907600444,2297839181092961383599183144510,29856974723800339592255804840257087,1306838495002627783661404677102453683693123,12133042793893494673844923473066356216504133188,33060024428307821405778,51426725805370403228738087829863182936037331469071999707817564,304676020473101509591967326,3451189148037819258209851002449306204005377960149171435232739040175711,37634672962157171811937,1897349297326605252737129955809113508900444796707987430025113062962851286246401637,307093872112330767941445223,631639182581711398363862623775738125690484,2060145021258005580073203574390,4558181610442860152,199392961962955412395102782254962550393,12549966893952705917677631649244519681214568536511936315452504804717253068717008513456432901990011,309522350157098365767034492,1897311299181887950504232977475294001398139051409899967936452533052327327545337469,297423793973223811311675007,276877220794718876200478336,297423793991242609478182529,270822702007711314342684291,37783526051396674102917,2535609513880724191750686418566,379619974628471217819821703,213349856354515998466567698872810677902,2047347418577496177410013833326671870895760,1350402616338675437877422097699664854394522,3723878398533656460770491016859,1017791214227927064858658581561290757905919002899261088,425574948528828354851743393,232137076788919857973077667,2525699946281011918794717636260,85080734143412216007620714575462934181,1742394604990721202857968245374876093261480,256320610803686895212603050,20284846164661863190820631143327404,3451278015931056282727606789242884810116889235767640574289619520497325,2258274672583627942038856705710,14686138447473002321983193708701360,253228318989209752806616308317693290164,1822468994867730253194719405749,211586961295182409473631926,3109856503562993133414639052472,253901431413351854534928058,2495990595001978371718526412476,21614088737310196878623514505378940252605116632851456928137909066591636714786052581066,83086648750900355681845256570205644492,309518217960358054099691214,2535607091896960308352077571791,231612340687011471050974049147386016160327985743689358052176008248854408767189,257527913670269359289575126,12133042815827785082950561706269047261133055709,1548274668420137060281655335190443931686674506857167233483562159697968620442042223565820012259,33832327020622881016240913838122724,167502525477800362327216089487285266150,2535609508272157360015061001961,2337507670653596796545680418540,30830500683884164928902669937583853,268413411801705195739522798,1897311298960964644500791967292416208340488491420431403767038994875839912672962288,1897368296564471013972649020879316985362072457562854827950578082971654008123369203,34156647478486546852604745595627252,4152253074478996122721970145816525362934732258890642799902766247585528,421287737797585358668194702447424100116037096299498841864644306686,28272653807184405524538339980087155142149020795904130392272019916817082184,25962682755250377431154673724073846,14318080321078109810538106380855798781716375419,46773449806549502104435078530350984275945426692057,20771713053076344261945184036825053,2773131982339269646157919528927,11330118039870736900258375333520554983353329657,3451189148037892859902545138422579310426869996296544088820832444590079]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 122860831735747669103758595518178986726564550349031919256270144705392401042884546230843483780908346579747681902003462914917287658952791676279556095430883946772331832472034524706965632632173739522577335571354586242345992026943970628953418045983607434903201253476221332119114342132308360432735343749780546086127409070737808106635994728407823942665277138376259667168170575239768533767658719047490268751591890839092913943506301596191181922557283933975567345832206579146090385790615950096949696007577844755288705897591764346282664096535765296232005830218091389357272938339578475049846515941751080678948401700376753738666115525184571268949525506621418674559049985123555894368078999633915436167779750459913413896041341997649948199970480085249841007102757529534120895097573591995926447518714004353220878773529379567867167276860162066271559198040450098818964102028740901797885176004864335511117475153350631950119803632706428857110664916006684721870913196356228879296653114137207826899371941045864068167681115426575637638618717289213896519319459344561331980608590609961354899712259879251548563521819941449665751692206101802446340044223580834169360843786538471547358548576556545922286081838050660426524642087332773399461278761941867090566082622791027618986419712242033655683198514625632810418533486194191254845288166834468683002871052913209752997752422109622461669263468570024400444538087597441488397451163418615765325253947705844490415480180581214238530458526023293495120376202099175288669363584384857958091867415059002629380591346768231596832327769668060261269351960176426739842995007619852266798338917637551752976916247606139517842872141369137789367499353605347378538854930280181763926834177150601576554726553376285089351998351364567725889382411406552711417364474314755592144510026583911353701746916327799396634191028285814229884024508294510244222658193959648080127339877032707135075716778826820705665533152785734131808699664693099291911212743293433287445174103516346193754571099650207721758161302699434740247877056840239964419285904758680036884809101316607898138777175349134323512218039222209783246561075059329060914183456716135805544118256660957034194556518505359347342744459784691076265904499568407789557862054847605944760860314616189300760221969932929125060683105755964163785770048839874008226836015188758473742603384645739397538087126845814957437094540264169633165399368977438226185637698491598405575733762547377524851935076711001678114482404222029087848689452772102807851628319276097328820363585183670509444155417285528726951222656192618465501546692435627226277141499483885720712757917013837249339795049047778414802875492232317615826903032939332269078329556580713738768160943245706192957562930038365285641692922207040183261351984633922830595151438497165383433708083583614939931938456909030907865930775536426064947373717932567167695419983061430587482384277525744680457444826533823382967144769618111298455923479104456212102867422664411821294393339438481941045262229144499327752596297868538237712306721545467337738220114317757456126819968190555453968016807801498522663831052891991083615680094457134726678035706534637558164347653374158828295177078645566493112)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [680645161304301143414795733102660227835977,308312390509119293929662539,212686865038518680231740483573186865228,25962722369331634563323470496049230,85080409535713575534448354480558090395,3109852876785534289533021268124,304684728561435147316406429,34535655960183509002398,290170534095339424681732255,167502525477800362327216208232658151585,5298050807832898313995318287003950027383178715512995195314576426150054,5405890594501500873173986347352028550077727293203157485238990867146919,5459810487835802152763320377526067811425001582048238630201198087645352,5513730381170103432352654407700107072772275870893319775163405308143785,5351970701167199593584652317177989288730453004358076340276783646648490,3031252380862857524229050379591741605203236762523064308078375772536638743987923115,370025925398298037625616501415007520166410737369170991057132163452219077470381,35273525729731376752814,282916093842033504995944624,1897311298961005107460267662936162709280089831135833331892307448936515237118126257,43843343983961699070645471782322088253279871011701362560337225925358430386,653316735982324169138751503561766270596979126508554253953535191219,1897311298961005107460267662936162709280089847751264468272965382556512186268297396,34978377824552023926965,1306838495002627783660961901197088123168950,1897311298961005107460267662936162709280057164028608842558353381142288147769600185,167502525477800362327216087286110660794,186109120091675352249119000467085732030,31287857904560194234559,275668146175924032565717185,2786699488393645719494468459253392743906360761616021507735580826072488964948535498,696969406425897053925368457537443566364879,3109777922941762106782305298640,421300191665523052447332028672849096234376447011647332081699563759,231605383173950818781770954948262049472675193192297467275653983925060505839856,1897311298961005107460267662936162709280176963361564302107309264715277786813704433,5500250407836528112455320900156597257435457349460918895903145471682802,5284570834499322994097984779460440212046360194080594316054316589689075,5351970701167199593584652317177989288730453055136945747257075615312116,5244130914498597034405984256829910766035904477446783457332661174315253,5338490727833624273687318809634479473393634487761969107342993252591862,5244130914498597034405984256829910766035904482283077103659130616719607,5298050807832898313995318287003950027383178771128158248621337837218040,2379064286674597869600624086973433371960942704445182589405903741843970892097366266,13084452619153806832973221845359527422107150358365706611273693478429240506418239182373112018512124,231605383173950818781770954948262049472677851972847204847083650491133859080445,15542774161088553840314512694773044914423031272449170191151359964527233015572997482751,231605383173950818781770954948262049472675193435815128283559852700398657382657,2379064286674597869600624086973432640987051236841691023414277231199391644467898627,231605383173950818781770954948262049472677852946541546541344347051719031957764,651671231425002963096596534379208920111813110499769427344450038021,231605383173950818781770954948262049472675193111276782091762077247375080040711,279557612565959354433022652647309699551956952663814799108155102897055273363721,1897311298961005107460267662936162709280155191937032795826417646611478182587672843,187009079664240866004264039815899457977511943833613321341557442971779528454638514498316557,1897311298961005107460267662936162709280155182631300851922158764677875742354254094,3451189148037892859902545138422581969532374089568335901014963558066448,278652986868792821656276004326929236041641920766279073817863874467259065608466,1531978380609461174306931014171848359751789818333384243330203941315462917722929461888208513300,231605383173950818781770954948262049472677852946610876020723508461113431206165,2638438566566186147349423093392893554756825530858896889892357361644170023117859094,188998372609880012572885568808486741337915230161447490446272193071360787386659971725928728,231605383173950818781770954948262227922200236049496237840486801360507427072282,25962752079892577412450065121814811,4543172301152680399744641864567400368521338671681859165843675339172124,1897311298961005107460267662936164171138664341694869554516662678136522133771266333,307104350277216630478514463,2416744296976998177245586827553,421300191665523052447332028672849095966975352715360733516419311906,3109777922941762106782305397027,1897311298961005107460267662936162709280176967350627790450942346366244684762589479,3451222058932557354994772934899072803141412928088577152626789991819628,24339961217017412576773608484186477,380875690648611025428647264529911618923565530384610500514608154449399102876015,2535607095586705468466754136433,3120279309598107514387018280745335379320309617674383166712033518614160516836010357,5709649634589860342822431379069111407158929822,651671231425002963096596534379208920091996397874602817133093497250,3109834742898240070094595467684,3451243454509245727022819512461883120332929841010867666204000624486821,30586943388243852857990029369289126,3451274719095834829936524241445372740871899227459913373233917799606695,22828256813044233270472873797113158357121577815614767987244652968185570483531408648644,6899417281278960541229829487566294334601516103921700636967857199315123208276941038190976741134117193747540479]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 562456990562371130616191365989860175333447886012545527202415367507171741971189014831249983032000116848984170008037217353275887785777756850427904051083329954232568933008623099742146433765216279135838730423938804073876466588663305016781370220478241809872479398304846360632916057349069856444746120551316190308966156125696654721335327682021513162888250860050069612036516872845930303524363940814707101158331923349557289863860896911541068187037478590551879130264571014475596120699337370526231400118564369749539191085648546329600025915346135260480107745793450470517780051014349242771749746665851926051750788711996563958352297501583764998306296722327421768675922510730372006186326456571520467159600861425135274181574347419387648826107924583913972359619259253422822571972099821413900110409312540113914728072850315474658645788124844261781144886068523191043943008810169335397792297177288365175802507145852145980875429532808511077602584632981151954418092947729444591446776781853419021036393072006529214629530962540272643004697045679949003160591552954081967335048342562354936199604098282974418060573982485968517059956296420723992585425433225882371479987660078377188809764830015887440525311944200343082627977818332290308948985935270860847062042716945717243577182357780504943377869337842407930484084331078074225099817204017472854632368196708684215701258888331704682361381053788290594916347829732684239563352782922064834118304878514166385242449948034121189202587971593146843167577976066121267315695126259917246097480131388099010203821354968098498580894465229700555262592919746468067679629828962560166394531151661053466787605618791889072276340981042916736722887269953195663379081722416519174896582494333361750145640637439674377078419963544127453238285473932461232241104660644933206533019086641852505432554416806010228521978104000818114307258351418673543848197491429436230523023111992908818833855620425916218255729698237807679348637159211943919780079933876438519712839478453411950272585162313966784740759785630732090351835649114372999864608617302029896102229019626185961666974915059323804047419862066599480506436332977883081960836779597254303883370491934047223835054235178636546127076817920434456507512132031947793000325084005929841396752035009370871010731673075164694747651080226788844238695929769450748825450259904227495648476192544233126465359904471577698730347655319674991438802284965152592301060842165996796186864165479556164775638199092094597979866593825303993966883902016843213629856105553404343047839640754482994655469829253645697446547423726037982063448831320130889178471262426219113747746358824461768403985324341318046489366794314310845630959919819021336390775327202010057102505428879050960948810227491507590681602589341315008574240993201311953284489399319389827623540348606239362716160773070055070302057688890485581476121543624070038028805315423998300365951741598975426393012390972324993347424847440464266920703773599855134385746788571146696478006403018354615788457616637694963594530830118574270621505871994100597350002268039245738873773577050745124734461783263395423480914934559277028441284770456241144843809272351274110400952757409158117693378890501518316680666192354050297450321330990971684123871413310220521557541215341029113860)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [85080409288071159965011634803468315182,421291755240790692748385368029671973029819737509029598502319467131,25962603507745050016945417319623292,35340392484715724484525852560086164660031939587533591176290254146939923069,380875690648611025428647264530643663196344855836992011830328681696335768627838,22828256794951277588411137672839289303895500956251625572052935937022071632691829287557,3451281297096620909431728327811488802174584030659462577153553978534552,28272141500726418308321650506091408811993990602050814648206762168261290764,24340129601038763005572956227250957,3050356800613450082207563688719,51428246235517751696093558352564324521567880110471562137086747,212686865038518680231740483573186865948,35450820426264373505124808653793236195458783523030396341422885142346378013,37340443892466804992800,3060328025496574568637892537121,231605383173950818781770954948993023342356081973646415249927663157624598997794,92966700533737013400167867665411321090940676297353379483027312759013165594094594652300086219714472739,33832178442429691468968392284318501,25962752021863400093065534578928422,51428246052920294354319000135754769651966322014929655313115944,231605383173950818781770954948262049472677850836873809506569524959037796526890,4947571501159939996664647090872694828625895893635130806366990903978795,297431321127621364546644781,421295371390864625918012799536203425009478863607393416630381226798,421295371390864625918012799536203424870829579207430825841679313711,421295371390864625918012799536203911886344554390314013356342029104,3451251682433963015520360853860476130435007113882625039744327738633010,421295371390864625918012799536203424801498891196877131057078905651,3451287886748443473519127324061318700248336057660886553562997696408372,421297581347601070650407796197657396384577041103632506990894689082,33797732176031713471291,31879811257309774588732,37634672962161467304765,276876482852898336198142782,280504588657459513487665983,309522350535453520957975360,15578752659892632836814064888851266,75109576449610175839352382376325229379,164842852383184686497463024529152027460,231612340889217653072833132431557249189705445603556830029401335858749292620613,696978715159895061379396164519994481093446,340173277391802455992977106842455168933881928908205750456003518801077657709383,3367314185648776187850554518345,127326405927637433059856491292816955181289145445302752439219465411135414284127496485776217,1897311298961005107460267662936162709280176965356542110722487567614729423306238810,3050430545678850488929169845084,3451189148037892859902545227794343482586247822375767963084937984650081,696978713618045688164835447572113396640612,26043228021892487421968038851881839,696973394109864600422990007352034413652850,3451189148037892859902545361609724314249222729771433775598642576927696,309522645737439278428793809,84217697891303827099091670635741431604831863657023142317451276882375886248309095173655859623062055892,83085918029501875296233543432043670486,80427787031858303840197581916291378135,46456337957786035037611082058675780638997611563144030802351314712583519189518013175261733890200394137696197816226745910040447151142892499852776639108557533608422393,249133570809053485628729101294248433873661030516590060184762752066014851134502664586523818971138232987032772390881965249541975039]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5311817359018049186224595701601366663548965610319979123741946325258145080177174453290917666666987632397540129615648064240061211953980449033530189887464273887508951521910043694351665289997913507965741018488222378480752984888330285747036208231998279782397878671203010161592310874861260874765950679933317119510361791391248841519258299485842590841032906219030602411902109602279852796626883499878370883125184862724376312098174412632009156898486956607990746933160919718955853530851584242453389565169421522950608336314474179064075095807444145767912178545292047513032484586514029263684038221356380824061417461225767481088212238064216600992786751010168873798311400331203244414063564823702112464332177331933307908558462247564811351021290509228220585983946963447908676393914843685116709795318468830966212713688868663998213314341189767811659918505764303779088520859954352713276984018179327393587468053273411741545063531357746031279712491360610996067333136774388741606235879265008406893610631770492004299083255646820764524605503630115737453086725376563437212885353243191094832105702081674466405490724462575197480558720902231645792077168893952363129733186101769214003506089449221463338919016958139730112902256108187284927885456513516144720903086046675608783020020420843013428886242325400743107030096568788743710762740586809876940445304283899138241501658494152796890154405391556465087593929466985140276072221724032481117413268670722431504685155353642075750112133905477284042208555931578246661841936155983502178369826104956935924936831852139169209689689366567396922708391603536343634487339084498518242477265627121826553147450020766596243828774982735167037910657524029934310688033821247403371557994814729131276325856011522191171556498671838040549844330102360441804916556934873087551439320903704540628081659691951286214417889217694625497409753278586248591319678439767735334672186469482834690371476823099536735749139970417531761577439931679137091657329339891250047847978285689238052853964758084245768721213009418059737167574558034298264577209455456250162073746474690783715638491648381929579849691555746662492287849440457568699968046729185573225189223231261249318361563015653829783722015251133650672695586512157379512192018221319067984974530632303511253240809830019396971210464772495659648665817170645411744360730392720160593116866688960641521125126079404122146688132274190919049078132992897165670781606536387430498485427024421891307688495079710634860212971278977776361468731343867235873474616033829490481239167225039724375098904607214281561130908039748915875832006990901518449013874358109396366860302825522243137254749920596178196301817971262882325841441935871950321722861403769879824254723975648690715051326512384344080101027846723136682954819083512384729787743276727286745417180332591168483634672283815563413683081584509973556566272032605076460195879280961760500385467446609814733126010390533735432180591352431805642893905043518228080120161224538392773887646264635399252989893610997678884451378293049899947075664959984060038867239391333574672015076649596410186357013125640899698232076)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [30505942512520507894598563736071385,5174360963117194438887455758878790776087784669,588077058089870051169119714449497123007711,5397395635695091684719590361623046948576373988,15254214270175963456093280316828926,696981373615975756849193739388590790520075,421287737797594343249822431835794429518786806266005240572334746942,1897311298961005107460267662936162709280155182631300851922157436422195250292993344,20690266502014485256766134229216578,284131365341600692288204099,3090490882948668574283044218866811146837542029938708483639833235130135873384656203,1897366487975644349950669357810594523526930944623144642072814051002190647774326093,28272775133527029072919242104889657118235864973989604913740325674219384143,28272141500726418308321650506091261809346542160902291153591807567821843811,28272141500726418308354578868820517479058184155802134129734379778520558957,3451223704437114676200815089895498554826886579777457046565866173803886,421291956108046225122214488504534992062336974760572290434529144179,280503998127444381971787126,421287737797594343250357687835508222203136267101074722322556300664,34535655960184314310009,1677063714910133099379513896438990621846908,421295371390864625918012815879062606839715699382711994237209455999,3723869935610197326985517903232,15543218835278412867577256533582335212922814617416410945813546109476897404074323258762,1897365576944573830507461802750007060387597180948216311523977047567894442196905357,421287737797594343250357687837502064167103079967581306315397836174,51428074437366421925533734388216677956763890939599809622224346,51428246235504232627515054017402447056940495137570202341256668,15542774161088553840314512694773044914423031272449170191151359964527233028767942323677,421298785594734325830840864115157708650588581455387585567119551996,5397422868257550006438938900429708775227043327]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2336427612686608724326637465498012162747925168683959805125804924933006790284365602793130413566031804619536705388097763344017709359791185757872676142075633196069634008267719893387022938919950435882412056471734530493245933510822473208821866050163754268907378609085279752961382460647222248283187811236142555743388316472918055858556563956648099079409449391807821592434551930422478426485760512822999144790439835207820212698739588161332231913891178938551972987735342291647391788307093979237504566806337507798787974228704368558791336248508969405545875854081750025390635603916921421160651013969289526946252661294822049013811351646067982431212830321478080002101745334218959649181300965557663785581601752628859872513032806685639026810097768929477526177351487927002242886165949543913979796478125824564388841913124418679213297385637315397053084366304143666242827843342540230257004506458832712909718962845595054120284175444555390946004547861471696511390071498698864758590802534658309320010999981937587583380051696094041678141488240285339837349192005974662237499921044789877742643589515023515984316738856529861636329465615900634754887573880937306354887127519417040100198295246176696217321487856681279358141033287217696627234601530720755459750840313970999344169932683726874835888318347312546350978492094245087513000145528900358684711430273983724232044272103686673237006286758266491085882016630783493531046679506279179082345496391570626738654567390220571830678142806531226067938083866129021543839068359557751357505546908557969058057152340576520248476118726853850082778404838214679754752682119896262858442642114908470666965240120672468496031784723804415058527569568801724292411574707545358030047563332112784053469270798101125965564581923485964003388177737331756935885004359326958246963890728429929095372201331728089497209732998119986564184028239756841211768711492981099922390073345074424339677684287966083559435335556871233693645593042545468228849838132786498235207427973383766322788831904039373034608845994251217481553385308564834955538517619699651058543243106594624144786892632154279194496804303797635099609271142228321301254656570910262955653804635168908056776168719682862717775058701924828519638613349795126143746419709595416970414673886592034792003919490946846620495457743662200844127958624075187957575018815253153479790984302527595923884948682599975015122340392701037733976184207228372368399540558053273259896279423420455987318151232989219687813042655787658978691811367350155449931934708569099464885889112041653454652642572664860781024762235580983023330384249331752989356064391990165341266858273340568175828902197583843018261817928070594785010583046808774573548520365052901551171416333953266048963816124001236747640498189700535696311163041782083707351402551630186790628978541495473341856182934726312323823398973847751478074257275031861496732876891423102626742047918207597920131854140455404588)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51427240735845486465108627455703838807206717092897655847562756,2297839182273552999923379875333,1812561849104189969186604658185,2990990087325772395229620809227,421300191665523052447331963330656764103762738903471049722196405772,1897311298961005107460267662936162709280089831135833252650846160324577565048188430,15542774161088553840314512694773044914422495896664746654861782621687950841268161097251,156175039006834094190630340430796516836457652597422116905245654610745543633226891889094183,1897311298961005107460267712068810391147272965987473641395593764450912656274796090,421300193014131101761611872810578951322411512352895179191028723262,421296174957978442649980488551748911744786360026305210852769705536,588077058089850242918679794960739932810818,3451274715078391633588122429196154222847160103012854913917820184473158,151546840036051786478649453747959082569,353934872534008014675695895894258894155340,3451289531850726809309980402748261103161228055033152728359254931975778,28272653800602990436533375490225017001446152322626522783102467118929981061,3451289536471311252592255782246186249310754854597304043840959610793640,3451289533659439436258390142038472127526550278241032442381474335207126,1897355630479575385575490877945546966050635867911867588821332355498134494112034675,85080733578837806386502371849901879234,3451189148037892859902545227794360762631322664695984506464375537414091,2436553755900015493228981956556,309522645683363088961089485,22068380863840977312006823049834446,421298182992967728709532213607642814067421748297173198756765937616,421298182992967728709487601220233669513722199961618505028597100497,15543226217023660007753636406456108546871364277491989430436328934399607157585651445745,231612119898516717670597750398795547145763285663094722169389622464157672288243,3451289535065657254758248648523398955064552143135377324946131050573823]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 35814152560996231114715490231725194785109811797351550109295893263238101116373121349829781359364663999694050935074656308207173128819422400865781776977865709104341601323862821778023410769903089026519122909332900301528221661129344542334766682900350623649785270503125623489280652439281068845013248252626051573215343720488686693450254936429122794413371588442126200912200914582020848074118380242443288097622438521546619129693423162862972011764215513037130886016642856026681374147895497056484749636115872578019957370786454500406397043924155159602809754138566224562184287346318343538271148216900587650608284215100550749010132537522074369172228807431887436605242201413680795630584591658468762672025724207205978212079624316252765833334018467879858204531764482233408261272705888311606367012009861445841505851122519971979975884470289757618029295609277729439233645253979337333137916485334447779980227922338365124537774914536464338834503461687016326350470709167271609119650359274909611056306142792999132600072983825901243327595640020305188146732307620363122229439962375319999970829368282271689285539141408017580162581093278585520928341190971323460993579593919777669514691738716915057861225244755214348211862693525108088739277976982681509271800901243127122158392909372847339999621208403280020353143120353987482562931795329344775891933647861748159260877973059875082174798350453836828715778403399540885421682951556219081848128215168879241349471779275342635104950639298868654928826921426729373404871233625280545005831765353620626537419538666484129427454178393767477209003109378658416321711905375604469496396526269456575064521233385978441570669958041759057952182053617770977047199277411843140074641728999570409008656637941745829316854576668062003432902557683430226297861046450270769937754505994495970875541245754802039194455262402295483451404245715461288711670941136200890136441174383860548848499188758999382763477402018605255370543222319590879212424853940541488893121718318157337249051756315603541126136029758388416924079842372214326292402656824590751272656704650451140495501444930838414306201057461605455112261515460710424765633937112149444798769400912671429955909677812945651052290714892573858606642162170842640642150240508322776384745573410024181240352357984792202198505506049193213507858880941633952139451661463194203702527186973753544957449527467775033038722206425197955831972513728541493869871636020205628033860722921131281266139908711300413803893321797813116664467368491226024174713394430061681962894687008556390005469708158971638105827209504557191567205062102190422540476501641999430453391152807910138210476215147405835526644655753466543790550848585103949312866248866091266697221919123837608764107445430691112655539897896747087535013585831853519356528668992122225493728868012427592661264829610031887203243336821176225257755427744476428441587122718613106806822348147636294076758069717826485440940087920239179259191890876508575637476)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3451289524619407524442501288635574934557192062576480767681421523038220,15542774161088553840314512694773044914422228287722363638238034525685487260364469055501,842229881194532575394244254729162327652360425030148705035247689017522574821552286244621843772931345362964,19064335816263927513504680228368715434138164932224463122684287004776364767909637140503,127330231038771996693722925940431222567473072029226787995385470674967984235314456116506652,3109815400085126236027799711773,421299991705594677119226891431258034835945407842053105387939737631,3644650234838872595242509938721,3644650234838872560057064108067,1372140806113260408981964200565262479503398,28272141500726418308348594385437120689570380920456663479809337548128825387,159656301661702600354245452142925451042163463140372413182699121708187247768431760180195383,1272149491666300455630629935343632341795548090330329148,15879459185294083261562702769874759899877093438,276875449727126210991501375,1897358344798419115976209153484990093194029410655599387946875568439648619031081026,380875690648611025428647264530643663196344856161560083090326823690487754666056,1897311298961005107460267662936162709280155189278820292217914229073573211279994985,2416716484893934514337261465849,15543048360374591490077466002413026298311117559032844073608470492262550361287477702918,28272141500726418308321650506091272699047222226665436234357588768417132819,231605383173950818781770954948262049472681176341168409568927792142448141447444,304672625551501635699552533,232140323001598463169933590,421298182992967728709487601220233669781123294257905103590655439127,421296175129668826867965353403883958276756838701216333484749402395,297423793991242603572080924,231612340970090908444781451058668551065017271992449407755485626863035851649310,231610242596568549743389121635821668076030757436003386644466000412104117891361,3451251684643919728021312147505079484918246225154825460182219572556066,3451223704437114676200815089895498555151434843996826622475619773362468,28272775140110252677412680419159464185588182343519148292207411075917197605,1548300533113797800938356421238069318039966661573504835487824326625018078528385739854094872877,2337507670653596717378963681582,1897358343031315883979631863087793421058243830457821256235855457749699732622979378,3050424504739119251528302047540,2832481768008691151386056274230,51426725805370403228792539654710571441938532268008763028844856,2379064286674597869600624086973433371960920921055814061024792374062773365449208125,231610242556110528187681420540405282200238545859722726028324578861140101476689,127326405927637433059856487995982641073610751336328973577206624225092746861889807509664104,276876482798848541182439785,231612120127694370516478515647185991488459301038387823642984090373280937455982,421287737797594343249822431835794997594615553855588828481651650927,37635519740046482911600,1897345678823749166992496837648056082038303968240219056694365147655383087891001713,249917580774117165003100735619352637810,28272424586748843427437081601642525339735518321990572061658411066279244147,118395950399195983826317429840086650120174567567737,6277862067006871869423706071259123527413290425630663815547,71786750255154611560057517348058739068,421287737797594343249822459058383783193863883335973835113791664509,2228553225847373309856448688510,231611346673723546534664700121259226724454074796179514481515474943377046679937,3451291170123964845648543443604740211538024411499044422035929259848088,28272869425869253196553596225077786639323761679475974570501370501783794074,1897358344135811020182698103396945955092474002870026957880349915978112026424029596,421300191665523052447332028672849095966980189600185578074314027445,421300191665523052447332028672849258533267357482142892456481829305,1897358344135811020182698103396945955092474002870026739996857191106724457108648378,2297896008576269410524477960665,28272977265655520015552867890099403578420964125734946784250690233771143678,43732916042413050050046515688525655848699758821770813383492523340823179775]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 363699863836012568082347640645416922832876432220203426717412866407524400037255234462948154401955594121397215524036079203435053440508839562999695375658708312991166241720239087039089129782980564412348360517325072689854995711957990511136844806675219258550022841277647194371380880270342290568601334453198822201599784056138565956739270407927399240932746477567399087559600298602154334912758624100322881721123695734706837954790508401889823503248195334029166263855732355226134228144445424946961508989622183047179638075814055447557929487568850822352218520997037173310188836093535023964519327089430299834885297160436008302171519326320450370356030923042270538216892914945522835347422166248066086489424739579372201454495708248880311305837899309440118501412140397859912785879196818428172561052591124448635068329896871771381253356703139468527328670488645835507001387436595809959589068367870815604776018814757713824477740213351290915009567693709365791135160913074451908436322155075305404215823471245341459716576029170586041607174183929010389760801056354292318984201175206662115312634068617423236905914002378626420324315933041402155111848869975596559811431294013284019301134650155421412836683407189456317206066252926515295219626342715298082379810288673184036514842611109690241833729052231803061580729787481673309584896411658368636901169990104114521641607382001090878078527350517784863226691222679272229251385842791256785018472410570710245135762756653789534574945063361850398639176164008104711321723324521859693984194584259070608315528457900951165079748060836341847076266553034127679422404653199187912532540722309281735881622247058764217257943964141477063692562811667977778747077865020321918459140922186588561625630221567325507644416150468661244428710374444654840691592564109673205629681506257373588990241639032534438485980833584384958428886554540355862884948234341360204868883955999687148767409144438466846402740216121458817670833155706964706154741147508971486686140285814887708286394594970471176058370292227868451299961218643613684742636670464928996877204566842233901950134408513200852161900591985122511601030918505058575137991068199105782072113864878307290371280384366349956427162581676400403392640251341049566663094132210132438774467809496587080538628369421514855403297465303711784592931335805524037248174114377708500509268610067380129508314066313480208156134915999159256885373401857209091363635746618666748196484533149513652740464202736301047486417213394133844625727181117610320414002146093901705021176461430370532201372244904117339247447184796703309173937551960651384049015351198000675265396377137422623261976620889197179062915674979583452062692578672757293902824344822692847600945275148608393497439712048605881505435233025028662585734004863121330751378011887447815347510083465992312247372111505067253708766988762148249068365087341136691697012550178212872633427471880749145867807748738438851890064429518544949509390309196541452005556543573604695988596457759957603778585000723093344400882334510735810367775594334658063531066308099948333759196010369196851617490812704240698919485)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3451291170123964845648543443604741541171787250082356682194830704456196,3090490882948668574283044218866811877811433490230878531776981195045939534780740109,421300193136730745030882981487222892765529888346634109217450406414,217629966953473944232964624,25680714168521618993682,15542774161088553840314512694773044914422763619953304287350689466521178652844746748435,3451189148037892859902545138564140099028950540740480334393026401808916,421299992244991203329074217924925452341330599209109701498695496213,34805823226624287072301441459663382,3451189148037892859902545138564140098785482333260929759227552973206039,100624014069471452845432704649000826834397859015169861177723526532275977190384168154386814186776670751,4209143639198070324804252512800,18499786111760451003080585176003107,696973397761173752458366480077894745862692,28272950305708852864913075415782798367424827655957078354365303835634086501,231611125979639626370731569777071343775579846678218698302618629948681271816807,20284826335856732030056890752545385,231609579934538047731831452920917815982760174250564390902037595274071384699505,421291956108046225122169810778259100930992248941084074861168865906,28272141500726418308321650140715852476620812609981082974521052656791663347,28272141500726418308357572024307575657372374343210798389383775050192564980,2287990063768978781201242534645,3451189148037892859902545183192853085525001539303593529980079876027126,276871021986051799087100663,231605383173950818982981525412809286497659139578530519344324003220351303987960,3950053474475366324261967532652968493701321494385966571259395913691897,421299990798267520073547585927587553589051131736273109232595153658,421291152933299159529997284548375505083887212502687350652233233147,421297179686652785019754829596846835545786196377755890977206612732,232139881090439204602032893,1263255766827695813455123735332400299160318,421297179686661764485814590664376278985398405220628657026750657279,75109576449610175839352382376862200576,20771713063960218953788561349456651,28272963881129687156122091400077659082554893857376258310536403062281909005,28272869425869253196553595859077907441707890787765528453427467690364547858,1897311298961005107460267712068810391147251182596400964727388217606406478874719007,33797822252425529307981,28272141500726418308357572024173771168234665302339540471631604485866304337,28272990798285802943222329957173692916554609538494048947300294915079287732,421300392532778584821116406077250050080592197954577892729905656764,3451189148037892859902545227794343482261650026051111337498202491761602,127330231038748472780840898762619196032982361927189714341320293345064380510155430222377983]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 88277416428721885707892767780486202295024537629726932311342049720328614273002332609216209604838525789950168862173691824217594077254479987072185823155637406059356945666297674715924372497544738007213325516775697947618114101923991944716081133173223380254689408091366302836966991947847827734310549839198008755206964722486158741016487372599590293569083024693888011440799428427563945431354006606946616024549105486806882328125503305538291073504715904760151952281184658840849030477926120239534485569057700451579093910900994565931975248938560725121442619879706038974253477149720918911812485618348175670539581194013138952879696678809512448361545370251477950920587867658565755157557773893037577599211467617809454671563584076287917268794024059672993357109060644008059163904737016906765625766831184294677773546240417581376765418498588523917736678544087346385446722447872097307531114204081514379101641517082153344912045707848265412209326943992347999217701906158727719054343925916461649994350564238149187854798919091199007839856071661269853697475627690471341376591732771595552505148152096619392418744713788976044438882199129803508958203566718842164645068777487092584973653867376377154289964906205009539782150909632801978493531670024965828719094908265168675902496242997084964275358979889801181793621234692722474449964485115002778761956044297875298811157768951776519484535084534286071300932384231259083692367658014307489789957577292662024833983358461489280185150550112826548294354907244069540439581101298471270304974894105178314818414538707872803709941529906713238212495565165089423729677208087900442571959913794149439566654888679878234042352965472823541447150103256834655755932128936022550174339252387962376056736161858208287941447542366165674708988958808532179831087559358006836549409730044855535005513360778830098148614406653869151285249771983070225203937238061200382238025493874377731770430901962170162583576286805592375777730873313582318319413538995191062125606306778137665934819517910462472973953862375817766476883340565510109719417004094841417576432829419215845258779987098939011060210079669693482329596794956014760064229691481686279318056464609618743113128133703963157443612597758471865113929716665338115635397964564348965932860092125744237656747451966606343545448881251974616626532866223208046705008685897209210308395264177123472700377479007695127649227483263842512271840538650359557611767531112693331738445690480024106962689405546295593608552263216512007078612242055950197286903030331388308214986825568546205213288509098808130976947307214580926353348714948388201866022082465201950953600880301128617082354219332847718527513452959627057572207352982730411932482164664777576866675020605089742720922167879440557179165929716778460220621782138312492295162399517653376278391562090281496638613008516797364689870949819483542391990683797578914832688909112304624051266642830856474109218264055797610526333045362738159225307269499772552038280742378001293367835192076474946938498189060)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1328616569487384284585354351132468401583147,28336793219106019390537,2060125676673878196547737531571,3451256622162222211438309138540847443793347196705001654202864240080052,305894244352561382026785973,421300392532778584821116406077250049813191103658291294164625929528,421292157171473160079085741514640118526074390490626907743410631993,1897366487313076692430448855989054985698431743431949064283735099031102295786304835,28272963846572283475359649073008316838864163701136808873171415562018272583,8544950477295203984913522688680738150950957331971801860601372989175616848462119382360879990748493,249919852403992775761147759165726045519,15543241093600097252635268508797961890382531666467435219268089399955687213981595252048,28272141500726418308321649774046999922380306916850803135636692775461664083,231605383173950818781770954948993023364139474263228066146237144035447700469140,166469792717371357906369516456613430739990567943975226178982026580840724542882,231605383173950818781770954948993023342356085138108365006619175632280537249253,28272195427202172646998826931612806904481405427746404330129543610967569899,231612008904366922669367895842774676976830733662105994667950859681610908055024,1897365576944573830507461802744010153794213709031226692962055579092530223295444467,250569295010881193998611668787658733046,463020773816893801641591472729298628446991933786851902924266946577129435900444274128019457512336830548057435639264760,102811498654190385497785254756194801199455168223023761746213989710109026561138964059878254713953334783]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 435679575275797065388778316358346346529689663044036773336656105134983852765111184056224087334483125190022339386012217836116224106100364379069147499958514900383199249524172486437212240250592245313981004353165354821201390375014137590018380626965857164409511496167852046737913773666769545612391636139113540123325026687225076597545517235685210942764405957649026013927756998605322718848392445304903128299110351509647268992050525240437807441889549816077948854986864422497490906064367425462855986608919380325656485637283609025972388998824946270162693930626536393415893550718185538976046561282350180891743043555847699352726301910855792697027438102548495981931205891982617423927888602953092632249243711280976588510474174076189907454874209105017747063405715221730954958835673452582602575168808144967543579641303723037185424663982397361629207075767984767134768749632507401851675526202209458795020866623283989258542695013350964712814977236371597159583393244005512165643554714693785979624735273976562821635855110832683421882467738371742705818818656053253313229407136921130443068374768042173759516685732888813976776907029582943457599193069403561522308073510890161194423143281860045387558803561468126709102821650093914961046868626897585562617523695879420817120260687656568715141471054790785732650863595875365567320034175084686352900858391662580909811275757887359277189352361269914179791678630830977562655357268521660364439181000774980110733090810665596568133736371463290807946272300591781027845140942423315131295073980532015386743771241079355456858787107048028183457323167690329677709671043496716559842305033144862179950854082699480276001342862702714803018817465790651111589273951057969403721050937908119066276714749192893004500385354629116615209114605130364569988521515300154147066419582053146838303380968900610770128713034588001741249277961090211407926902141902977103026943091228680775986815214288444079726509334082567931238481397439689735622901563198264467445822983557826037178122125951501518193378614389920798734053426941336015519988585554660297258212105352170721903714018507784633348127770060738326718135412906421115600159493101760121942551491386015548450850231300051063430273774144052185944821152080097223089687402752952102411962711977696601579789259645257030082254931210263637382994448090158882171051740581610028847967216621196934557847438225827121177886608208313633920487958562851849388667594965327781310661771569598348890416521660346097232151081804658582383928862720006792310762720821800870928536001892393937608695366690297486978732958334868475119783304659412189359608427407873275130341553656388297429731645826125989089473574681494898242498563965434785438695912437573651499555493904302636201555546388329823458665496568909255478457998207805280727749151371841667647368223070342008745721060580227388578344602992446733698021741393918903544727599264836908295426005181538116999536)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451189148037892859902545138422581969532374046047006394894910338905626,28272869425869253196553596225077786645305612179061754425295285429065922075,3451248387005474494291447949689233303048362258551900220044277313877532,3451287879114850203236459133671840218147411557545711387338117166872093,3451189148037892859906930178748483356612838640763470006479305649337886,51428246052920294488199702555011812024385099963802616495093383,3451248387005474494291447414405993720668363013450181791450251266537097,1043080796717332727543741936382223751336114076745052580295038661495769295779230706094318565004,421299990798267520073547585927587553589051131736273109232595154574,1897349297768290082026944068165138265762793711627601727826244554963645614525953679,231612009173972971760911691376902988076104934592209848187028979701435656353431,696978712644440504751394697443645699274397,8544987156377316095460702907584129769616813978212450648154286140981097931642006222067615256721057,1350392646723048951787217096942814128354978,6752669206043074813109712984866180349257475333429324442528803891758171168602358605219118122807770358955423402,28272653807186615579279672271257029832772016476885288560212232553822074539,28272963846570876889640447373280847087059822780636732411377953235187185335,231605383173950818781770954948262049472677850836873809507750314751334026163912,1897344773093435579057470464627129879337639826312865882801926208656941850801125067,3451189148037892859902545138422579310427186912573378605032693579396962,28272640266322180632555434552678441128249519892237583693526451361655732073,2476175087612057426159769204586,231609469358290464340565195797480957064825377947564243148559518839474369247083,3451292827881522840031409323722590649204228461988579954797181610145650,24989077542822864854470062235629427,28272990804867821172507154125793558737144830426249701564823850577613305800,842229881194532575394244254733686781677941884757055287105462146082239153600943744631676686973756388816875,87771980319045882512313111404278995296319985319610742560923480961190720447508656308439852610288367615]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 28972149480992853744451459269834470576789511389228083167278998518178708640093459463863066946041189334451264887103221096101515785513405500004748684588637131612792459458021416646627119000943195017061726818133124829973699826722012012238290315868411922423012727634849708766444802242242576468336589930243700488067302790706241706762781235591280294884882644100784643146567010316750106736687696688267827240415938058811568917508338995210831055833625361246832778643726679994253481104721023514218533819677030042996187414871026921658531568506756894998854727293120868158394352745857071069510266059795263120513026669782492213983917610157711781320954533076363421524804272954981168247569634684302319582160567245336744224335165408561002948741883446697096129934318986174575440177226333306612270184849704488945784393108835791786089366522120573807108748065960741597481849843906099343023448123770794518736379889346947760897726376224805011639842426104352739649123876374001912946550868504528938546254962424489064790171937637478413259009404362428069829983100496843532619798820672788121338080620058057307003438205106518177763072502128782380416061556529780721075390922651906739960680056692312456563266276527700405145342537168545965658973872302254544384589471483519320516930065427065895025578918971346890773638925060892373051750326699658958670730940370145329658472587954247543157491428476581873726757187699054461680741109871300223233653479401775714999613802287645876146314376910933402567168485014041511468606380921100068499429839582973528487122607769311472286345489454975042010723046484721564416307229899481733474871044014532665990880476975034026771367572449940932141294296492117151507584016671655537416013328830849529706190304208393571311926974376599927817077413616047736902263619017596323796780101828813113170553703220301040874188785305299450006838655023140181745086279773503111262252463403802640375428003768580966973011697788127532415299622019453677374891278704525262427421062818197632227864156919601609282154314579831245280564501789469947466206985677158031018601733135486574230879096449622239509255379662152673026045046864618568411596009963105431465116359808562894910841722136796310287286033724572324298138476662799381331349041906348960231996791640253998563784414705872653118482008674667133350195032927582384544668955410878020491612328119454412112515672730109989158652528441154427174653288798732708210678099461668767722884230361482875354124755568316776861733414641700233540356652269453803582060752517601469191526410004774641316109153777165800721842983237966761762262734463191564416586427218632851462451549249062097515008441877596839440825061112167243746304281475718629396313529132467447786575073113328482883263660911823016132521698264917993467747763615646465673291990107209846882369501725497901807955904039762541407019675316753338503145846601361064235252640314408031807191508100615372157489907578386080269864386562222727159295002543741)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421287737797594343249822404592600013479842528549627046820385667151,421299990798267520073592198314996697875349585775541204398705653972,3451189148037892859902545138422581304918376153589069942991380198734038,187009079664240866004264039815899408922687763232673411144492199155968040291427222994467032,1897366487534040430123353398939928016156717519322083266533856646727088944176347385,51427608534775294278434625482648517495765305818903470606301598,295011698492808666714126751,51426725805370403228738087829863182936037331469071996486433184,28272842512001333695870516992318298193243155678289482838283714049001044389,421299992073426531635926008018202613963931044334417303560332425638,102809328795260567059844127687440644203205133083489031766907077586271509907555205478054118711424596394,1450496941556081730856193186635472831452584451224501331658272847429403347404801110602508548523,421287737797594343250045477399404587446967659830299956796191947182,231610462913188532994002265631008544828564613139044869178433363117089838348719,28272572917472180197713850317554483928725880208293979264606514287977183664,231608916922003560496791158001243061015223200388265350477905445636463626598833,231605383173950818782040710092646705362324548733493772848781525804283811903922,421287737797594343249822404592600256948043963323277965185237924277,1897360149190417794549080557779660765787091047665395438103777845612639938145434043,51426725805370403228738086498120118832987852023035008656554436,1897345679265501409313216176960649492729803129725893716954489790972890497685043654,3451264850287610584065641266714996015173808086330155944770728296364487,231610462913188532994002265631008500210734678424544189605720227301943946787306,231609358633769755092873520896524633045718881366757163552115618360448468662765,421287737797594343250090078889800269439870402891734572772286020079,1897343869572300914033609043071825987794836609055099514055936721970406350199896566,1897311298961005107460267662936164171183309390894812897048046635061651876965038585,18580588900150335618079754980997627,15543159554255606896299404989785822451289544189083009886660804918407658504939778783743]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 85280419883496845213871643826140310908619607666281539037527921777951368531509184036245134626552002877736752297022987701086612743800360591654014837409109027921920035519323753594355963232229423278689156165572923179502385570990246472280691818263724974754642813234590760780885560611530668183970604676031849410021978958877968707289524220797873881290787737003499270521967546601887299527646230268205058772752324689131714505876857176904751931939943560210550429514720878290177350613461902042925755198165087326473538311910035540931049440413033088638581608445801108097779545855888033919264211003536336538320517771732287479606066942503710527607258271704788486813555262557530888761757999468958792225701005773695608776712885677345426902661656008760224301224166929282299074163557307389892372168197892027934590036659513573113718655706736290246850322388858709429569849658805876345980429822542622311195475844372380601026556246163600332482013613376682672286988633530364949736216214574362974136662281435111202974961849702727465579712758791588163031065905181535699468782586411899829258300243347896188644462475899295332211661966735406909231789650075029403980134296984332371035425344129149937144035768520129139205808592433845657792939887645703780358545772857700950835659373347783274881347258078529330536155327017451075913979751223507731200605994048733851623952462723338372886213398221953346018647306774972659170617078723468525458420180690501758835104940583054716849751901444713815348032024259296472328817597788240283460703138387507108201038839614135094831321293384255475484978721628762985151834641082551982184845087526988160966408272874719840278626226794906990210531889404895135866883258370635738874603970395558096299660779624898729683806651225896677127464104034984931050419200543543292044041497585984182166789687326422421133202053314750012605408558362035434244504834313376444574822425254829517266697223706128306821634485114651076790382820738275244361793592996359396306197868983425337345975664894081274409843092369297050369043744223459846385047323426505723685415882009542419948496840611858139626543899580729099496612758205856136939246372423501644175148162912804403661164077355884983829466703235044766524655555060099890466183099213877051635196084703924421107666474670273869771642485174891272538917693325955367468212146313654390619132555110348254526453492962573672300653164056831407009223561750216852729073354585944473901594362291988303057362180713150973142519854404564369711451521499717147740623952873368480320817976039325842140234410430120316229802335638162867243652665464650960444140233593605169805190011545342141408443329858996310874333039087184488053024574975270177325769494072427311802869883177735279993494669430106232138766206372861629877642535944987646241547681860634001009124432054480263691772060390420982049728686703573163550694878699029854918297581461251058170919300082076862214454691981655509532327408920119339779394118439307520420840181006107103978845150681)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [37340155633507913841158,51428221643739850295221122907484533971130999441960684840466951,297430878387744798961613321,372361697308262978403547658,3451289532052108995317437423496203800727734357037607658360359058061836,28272869467007268864094811660521055161942410440282148800818458018648078862,71786750255154611560111567141462260239,41525058275366510741330213237604390738999258899923825173565008305976031760,2786652440789950877491593954204014076630577927052425319555174032063117059114023441,162184639830002964426851069975206476306,421298786551023516683453225854011151288363149652096245028233689620,51428074413419717508647566420144771189756534665020931931650581,421299992244955284003244317000251455848413980062338101221612861975,421287737871160116618842324065792675112308366220296777467260320281,3451266495389526079022511586475273977657684180184375298018122455595547,3451266496192995101152006724246255023828265481445476794909518873246236,3451243456719447587925937503033016379858487717493146953590688781187613,231611788776484667843701974079636811068706825393369246883339227801783601740321,28272923434626261443447036495043884110011519863597893539568989396836563490,28272923434629476055139400401928127424555737514026151977799844330332240419,28272842497187574369527780740576104042983564800418684177120194953420749351,10385792145795233564399451903834671,28272653800597968117546103027639959000517419253391383071508289851389033146,3451243450491802530673686949394005799504175721262451264362628341218115,51426725805370403228738086498120118832988589910843143216184261,28272653800604195296724710854963385073483347301155911629360342418714803142,421287737797594343249822404592600013479840110697987804367896722375,421287737797594343249822404592600013479873960620937009585399380936,3451189148037892859902545138422579310426820475066276501169708644940745,3451189148037892859902545138422579310427186906528601680776788372405194,3451189148037892859902545138422579310427186906528601680776788372667339,3451189148037892859902545138422579310427167099487973114692389986745292,3451189148037892859902545138422579310427186948845728004029441438399437,3451189148037892859902545138422579310427186948845137708219082732747726,421287737797594343249822404592600013479836483772702790913568127951,3451189148037892859902545138422579310427087871325458850354794295180240,231605383173950818781770954948993023364139474506706063506041508416899857529809,2608795791721433201320988921230670181141808570632120758280167918803845628098558930,135287949219134127892104164516934225474466582153428710031234169940195502033573080111561683,4233132914480448042105971191066674615774511510822642618363976002386900,231605383173950818781770954948262049472677850836873809506569633052025923189717,231605383173950818781770954948993023364139474506706063506041562460095385975766,1897311298961005107460267662936162709280187861703929983592917551023736616400468951,3179419207482927412368346735353483460113498428024693370895543255297848626562481113,34677824835423830360932115997218198452424798603671846768584450714195213274,231605383173950818781770954948262049472677850836873809507750314757932706544603,1897311298961005107460267662936162709280187861703929983592917551023736616400468956,824300440190805030897181760847922405915219156912759331363379381318136128979780103176161880225556025883613,28272923409943693083628945862719346371651262288856855555065291446607428575,1897361058012902511552098971016675185712998651288689965932592995873933698232761313,1043086765628434849170006513290583538434194011302477810508405434088580555485166901101554220006,1897363773436012167587121064111073565042423099151733331064471154262591328587365351,3451279659225313564541058173241308534871860920897298415214482366413800,231611788776473143285734013821778893384532471984591908620267790743394124577769,231607150074938782112461541776475804587815951961603922763727476987764516764650,2238261106162021375965561769202868145037474944125657872196170300839864837668912107,2238261106162021375965561769202868145037474944125657872196170300839864837668912109,28272869480176728836655523154406029001261184048695649453996181511982037998,34015257186131936237338383454104493337114964187826373445207137095248559090,3451284597345727401015591782235498939311756267485824886956563021183988,1897360154933277421349348378797381377575476723726059804085690002358053288522562550,28272842526810875177651989147240882559581521061506325025885132917728263164,421287737797594343250357720507267744370688952101045930714778057726,696973397598874832532938191768906101832703]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3660853191145121864481538306919736691220419019753757236744178103121958397471774293352822174204074929124134681512395644699884303216793995977237025444979302715443099203766265159724452232554599842097316973367038284317970223881141625741065520291386819069655294851916609290325708187346342216937423871750411835087612711453012956849827867429511010692598267773454613652015574674154979218931173113050897482233398743989886006126369682888710630311111805669755451597108101387798632921724942489586372338856362509826821847477592798394232006899764872308721538911088532222392762571308518959921822101384375899438151159108198423564924591555198244349548194498092595296259240023588037731434608213894729695817104634915722968947011530511426142110398462907542144752903721744978639352208612684454263930111999310608968550600135878713550169223960691009886083991314153309559456569982113621859296270686712550540734546945008479147343092182024435833887701619973275866117694612976387849635585248779040547125832017243628428679010417526063696288151253521508615814645431691375875902429052279699102617142379623031646373216650113632662323752262641719165253250381405882953827971857211104701117148494724564528825607212527412713664617125702321180021981194407080513754774445909258971575080275110194947717848683045568600273582923196993281170146005287411379180579412977479230828420576239218698145668282542665719104128865040457318406596387007574927957057919389421940877331243341633662444159898352985132632923660784676417461478584871467288379323841009822854115711592763600392974132393310600267872692510562697866178179550907889900894634092982780151189234689008859758132765201640211918161487828272890844660417945483668864793552459312126015666865516388281040728237615891885249993930232437646147901154817220930056304207594091532151603955212753402195541158133284570156833376626142104487681673237721764266468714379734771144710802730338856454542736475348311643535729396888276794577392588558823189480689538049148094748207654810709837937098854366766446100302001964899670997300163632602257040806328809715126897969501251150810505337797502934718762910611217510755438334961753119633803670437265929823447879167002756336390086495701699248262513441485354671564925303017126946425157086062811013313868529526713770497709760907024879711919442951671968259490450368170538412498521880851956894478752941332484704016514531151162707795051560424714806857386735150148171869465709929990609907562899648851388308911225634143147975195624243312872827808420055538043855892882477956974063606102938876558132410356290483776703566889028408251902047171267872121796799274241830851843063149778546104519582357076382316646931217260492462311734838921095023103483082685562727721241676332218703145654200540639919565230073495651566827595323322112478464550823965295187579836775609134378483528913102262756144039532728346354103049694923664380372647610917793403507171563843904652901952110761185898888538000298908562424316174934395774539063019155277063807416184027080428905359846810653344393256957012803699270858805812396031494538794499831394237177030712073794821546694057703788242861822347128763132676244276827853878424896832)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [5675490061173007271120656498222226186447822006653200052444929578548235,15543204018417211296339095629566482964754034374059248526348901204166739531539510737935,3451189148037892859906930178721258106612424162606606103970173599104018,421294165647857081233798680972810484744003285954924687269087689748,421287737797594343250313086341785575671285759336573263647291489301,421299789931011987699763077840133678842832348523566164699486895126,421287737797594343250045477399403208193587330717301470115080190999,421294969116879210728936451953856655325304547646717389024210992152,421291755240790692748385368029671973000099500879546582003717782553,421287737797594343249822404609880383152524698884390839749456968730,421287737797594343249822404604563471169385035392775611508335328283,324015290136406672600611868,21371255125781980785221541242721650123913695810618333089571882940291958451558853491745,3050387024349236269293706066978,51426725805370403228770761583227571953109179950420747636456690,3451189148037892859904372550855911081846465259130290882018602923113818,51427534974989332715769424281991214280923900868849923303685470,15542774161088553840314512694822099740430999918966860728615414850373648913658186710382,824300440190805030897181760847922405915219156912759331363379381367136789816395241914887823695730648333711,28272626786348847057235537218813900557720738250463054923929907613050092951,15543048360374591490077463591589073220896510071180910110764581146535173599351541087655,1279385922701125693346918758659282657639703480616097355690174716753912265946607341650995985904,5541701936801551938781623967673163907050959848731821273890414426930847933391349922707563551056101611402444283,290434033518588988166207001996113305698013584616831763527024492678760464234619535637434909472459255477915908721999709087327206911]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 592039694423737888142473440480683289636708722362080365074578712780381212716149703366361551267117798522291363968046529922325036493027716380646873621511377148111349546865521020028617894318808682108426286300654854510237764039160258510732125797329000500758682113992477730900761249282631293654127751272453104049824402544844508388076043588901830899170336143660864747173571340452369373035989801374317050460047904269452001549585235369780393964171480132301821197428556727627763768331337017349536414258919533447566370505850914512972551091670194258373752461908924860311783820613999603821451794986892720175087772768522589799488652769741030951577182791145555823604704306965424862261090558976148052960246421909396454180546199672179802043709769642377361342369756839788539972685055527335407913371893169897391827534593472850666042810082591889646824704689084616609424189636584173137928624644488565275053954116401547890202081873990661096307175675678576363123213805219920379730374207919376004200390823373487829513907371698883284497136112045176911517053303751068969368277390372304842448689050341200105417184578888201283898563808087259241765831494584184414248952106751014639917738532426165389142321734174710889993777682743543691132396319316214665487305200713753982599617508745370200394497053359583416871573991511236563732141921123746010004933359977427994000106070588168119140173662029328134475659426013413964956370977975102397153361676847285087344515231831596196254031501681475555151165914445440801738578631352655470683385786571401737436942058416473441862888596156588783072689025778376799172547235089030113063149292295171001321366913058224423075982965247673132896894553212271383828881136293702268518976048945064997364908571876690662641467560885548003052011347216792310392054524323374191492621468060944012134462298442513650001068061781454763047886847775934298194847817418957841320579850844989922404192397650221460357750610518278217115534669262414371098400662958804253513515800075447228808260982654810459683251862875517981026902257496282621960991673756548020302329219865302877222060993549432377138205828005633832193183227392655387113126951045134825043296194657416715595624383078236057663587733422880974784531357290650829379045266967293661209591895153555378581044542004683220364417827240678150752774841838599545472100688286353250457561688701427433642149018614697237913238992796196573256740322277987494265222813215513748417769470694582378700490369124720585632582613799108466619717601746879315732231944256345470627858302126362000371674202235871149833089655127140756778407223313652386802762887208604328125090910196004418460696422162922198716316321324970588499963508953571293593727251968841999694822706096288086866231693384901550119018445054565648809389996242744290534670257051878339335475392900082971061800406749590787146484243827757995504787909087087713491451214369968028775867984213913566096307667543009562614611446628519337021861794)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6277676489913379300383067199477553568479962405155640721085]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 190 s23 15872 (Replay.Compact.unpack 190 15872 1481434395421351505820537650545874930294161715603870718311283714391782311780489243593710336802631965610307907472574960931626974685374619351871706178213580993365496243070607216003865795848441897808372693127835720093324514929711879642536102719127214573490639397113259805623220738933889190129334858343717182485673725228925458714148324785312705279795818903058414944886546344687160062219536352713099707058393225347402286237897630959067896999595469194729825952749626092014137507662892177363981856367748627682519080818605445646571531645177880338912574365613789732034985597567912207108343136973962068249710249217718755626324004314741607243397030888240553814400053162504977028669256379358582393937336837237204176285865515008670883138106291615503090398085702222431338111294297895388389604147464772012257238705824619444045087251289340783486908182306328144312583966991839571716114386840956264043972760263855801892799274292070272010968248032377145858215654768793576745045052703638499871606022354844913086107179935651383743931937736)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350746029950126180823708331131148339881965071259794407424 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16061
  rw [show get s24 16061 = 115792089237316195430350746029950126180823708331131148339881965071259794407424 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have bit12 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430350746029950126180823708331131148339881965071259794407424 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=60 ∨ i=113 ∨ i=121 ∨ i=126 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350746029950126180823708331131148339881965071259794407424 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350746029950126180823708331131148339881965071259794407424 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350746029950126180823708331131148339881965071259794407424 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=60 ∨ i.val=113 ∨ i.val=121 ∨ i.val=126 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
