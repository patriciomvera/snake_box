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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 20341569134595) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 40133315338245) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 42334217707533))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (leaf 7527046280383705464964)))) (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 1187857))))) (.fork (.fork (.fork (leaf 18143082831885) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 85222151577731) (leaf 98416291111043))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 46732801122323) (leaf 29139004497941)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 99516071190675))))) (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1237015) (leaf 17044108140563))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507017) (.fork (leaf 119309428007049) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 120407194837147) (leaf 120407194820755))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (.fork (leaf 1286173) (leaf 51129237069845))) (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 1302559) (leaf 34636831121435))) (.fork (.fork (leaf 52229017165851) (leaf 52228882915343)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122608365609119)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945)))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521357631641) (.fork (leaf 123705863954589) (leaf 88521357598865))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 88521223381137) (leaf 123705863938201)))) (.fork (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 23641983311875) (leaf 54428308889603)) (.fork (leaf 23642117529603) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 55528894275619)))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (leaf 55528894275589))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 125906229436579))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (leaf 100617059360931))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 97318121824421)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 58827831861283))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129204361715875) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 97318390243469))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709974640019669132) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015240155307)) (.fork (leaf 131403519221931) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 62125695688749))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62126769446929) (leaf 97318524526761)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 97318390276241) (leaf 8855301943827497320592))) (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))))) (.fork (.fork (.fork (leaf 63225878437923) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 1482805) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 93694038668630720082395158)))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 66524816023607) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (leaf 94298575369917379513745432)))) (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614182553))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 1564735) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (.fork (leaf 69823216607263) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 9371810785588751483038))) (.fork (.fork (leaf 35737953509409) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55530505150469) (leaf 55531042021381))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))))) (.fork (.fork (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 57729259987013) (leaf 48933703852103)) (.fork (leaf 57730333745223) (leaf 114912455614661))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 44535388921869))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 114912724082885) (leaf 130306155323595)))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 63227757764691) (leaf 63228026200147))))) (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 51132995624981)))) (.fork (.fork (.fork (leaf 51133264076869) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 119311441748167)))) (.fork (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 9150562459341049888920)) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103053766813)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053717709))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 9371954918371161194702) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800609))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100056611) (leaf 133606166798563))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435217571))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))) (.fork (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 130307497681093))) (.fork (.fork (leaf 125909316706469) (leaf 128108474179749)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 57731273252903)))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 128108608659625) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 61030211084363))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 130307900137643)) (.fork (leaf 131407411765419) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (leaf 59930565189677))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429645))) (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 139104127639781) (leaf 139104396091565))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 8855504637150434525356))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 132507192058031) (leaf 9372026984762366017742))) (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946225) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (.fork (leaf 70926084202545) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 9445818464107209818288)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679219))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419)))) (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3244303)))) (.fork (.fork (.fork (leaf 3457297) (leaf 3522833)) (.fork (leaf 3358995) (leaf 3178773))) (.fork (.fork (leaf 3195157) (leaf 3277077)) (.fork (leaf 3424537) (leaf 3490073))))) (.fork (.fork (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3326235) (leaf 3359007))) (.fork (.fork (leaf 3178789) (leaf 3309863)) (.fork (leaf 3326247) (leaf 3375405)))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3522861))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3522863))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3359031)) (.fork (leaf 3178809) (leaf 3326265)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))))) (.fork (.fork (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3244369) (leaf 3391829))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3178841) (leaf 3227993))) (.fork (.fork (leaf 3178845) (leaf 3277149)) (.fork (leaf 3211615) (leaf 3244383)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301))))) (.fork (.fork (.fork (.fork (leaf 3457387) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313)))) (.fork (.fork (.fork (leaf 3391859) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3506559))))) (.fork (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (leaf 12080701492))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 647175))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303)))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 9664815120))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10604339230) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1138767) (leaf 1695883))) (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 83572547584016))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 13892714512) (leaf 116557896908816)))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 138548129792016) (leaf 86871619387416))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 105563317338136) (leaf 10201194520))))) (.fork (.fork (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 138548666662936)) (.fork (leaf 95668115193886) (leaf 98966650126366)))) (.fork (.fork (.fork (leaf 105563719991326) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 138549069316126) (leaf 98967723868206))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105564793733166) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 138550143057966) (leaf 105565196386356)))) (.fork (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 138550545711156)) (.fork (leaf 12885549120) (leaf 13893107776))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 123158187999296)) (.fork (leaf 125357211287616) (leaf 138551351017536))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15034081376) (leaf 15302516836)))) (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 138552693194836) (leaf 125359358771296)) (.fork (leaf 138553498501216) (leaf 138553766936676))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [6, 5, 15] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.upC 26 1 [24, 30, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,81366276542476,46182978195469,81367350284302,81369497767951,327691245096976,362875617185809,433244361363474,362876690927635,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,340888606314523,340889143185437,85771840229406,94567933251615,217713235562528,94568470122529,376077273894946,393671070552099,499224186818596,19596021797,27651706918,23354118183,27649085480,55572729898,57720213547,62015180844,53959954477,57720410158,62015377455,62015639600,62013018161,178140481753139,230917039886388,195734815412277,230921334984758,459649822396471,477242008440888,442056560644154,512430675628091,477242006474812,512426378563645,398961164933269543421546559,55572860992,58794086465,55033827394,63089119299,63086891076,34536232497912903700550,178141555494983,178141553659976,239718501879881,204529832726602,459650896138315,521224621297740,521223547293773,450852653797454,521227842523215,486039173369936,521223545458769,21745864787,25503961173,29798928471,21206896729,56109797467,59867893853,64162861151,55570829409,208931102888034,477245766996067,490440443531364,477245765029989,490439904563302,208932176760935,204533591281768,208931637792873,490441517404266,490440978436203,244119770468460,230925091967085,244119231500398,512434434576495,525629111111792,543221297156209,512434432610418,525628572143731,244120844341364,521231599505525,525629646016630,31947657335,33021399160,31410196601,31408623738,33021464699,31947067516,31945494653,33020809342,33019236479,26577834112,26576785537,22281818242,3664450022650534889795930886275,66311590020,67385331845,65774129286,65773604999,65772556424,67385397385,66311000202,66310475915,66309427340,67384217741,67383169166,60941766799,60940718224,56645750929,302267762492004626020765842,274910391472275,266113224183956,266113223659669,266113222611094,274909317206167,274909316681880,274909315633305,257312835670170,257312834621595,257308539654300,547622563254429,556418657849502,556418657325215,556418656276640,538822176313505,538822175264930,538817880297635,279308438048932,266113761120421,266113760596134,279307900653735,279307900129448,547623101763753,547623100190891,560817239724204,543220758712493,543216463745198,279309511921839,274910928015536,274910927491249,274910926442674,279308974526643,279308974002356,279308972953781,270508584964278,270504289996983,560818852565176,556420268658873,556420268134586,218839483159155665702949053,4107749085576597695,379611858025047785011482817,3723878398533908715133967536323,275657520292919820109484228,295012731564574974149791942,2416686261896018120986900336839,25962752021863400147132925538177230,2505817944281789580023870296272,295005647204103767823323347,30506011840789485172599468301488345,25962752021863695240977312612389082,311907879299243541086212316,23909610725211147210973,2416152799,4026765537,6174249186,10469216483,36780085477,38390698215,40538181865,44833149163,3490025709,4026896623,7248122097,11543089395,37853958389,38390829303,41612054777,45907022075,129756600832252,116561923903741,116561923379454,129756063437055,129756062912768,402469848453377,398071264547074,398071264022787,402469311058180,402469310533893,31289353326164871090438,33650536567599693697287,394124871286943072905269512,33945864629959086248201,191337842970890,200133935993099,186939257491724,472847183614221,481643276636430,468448598135055,472846644646160,481642737668369,226526510551314,235322603573523,222127925072148,235322064605461,508035851194646,516831944216855,503637265715480,516831405248793,25962752079892577376412472009822490,25962752060549764262585005237047580,110874169631,86178107680,26714110299565811962146,379619974628471217820340516,305892768649057683332469030,257527913381994995692802344,2079954478262363281442927644969,111947714858,86177911084,110337102125,111947911470,110876397872,114094936372,29856974723800339790458176694391093,25475964284228668315065503156441400,461828554846805744978694458,473913975381508598435877179,494455678061052546466844989,24339961177120204072243441976840512,208698693768209177803554119303692456257,295012731600610359648588106,2060145022143449308805405741387,117296390357397353511685126152612004619517305622860,2476152119350389026202514690381,2139382855178826834701491671374,113021456719,102822875472,116243075412,24989077512599129068293972283920725,2416744296976998214624686018903,5709682305685905030576451060872606052309700954,36750364204313750999388,461828554846805749273661790,295010370147117758516138336,85080409585223917500413821525277938017,278084965896596592349352291,19797493857452180284986300823703912,2228553225847193157073919119722,3268312835528038054057002471788,3060342529211794655077981491565,696982702843496172789981111226480280605040,102823137650,30830500685095895032031022117589365,102286266742,113023684983,102284235128,110874038649,28042366043830084112763,30550979072081988686209,102284431746,3773395991840173693419877044611,696981374102783336584288512231770890441092,30551231273664879989127,110337495432,3119763651097492908273139454345,696979375635865440794415236090395668844938,478750269027835068952154507,484784271504135513069195663,1176138162766888997800771006289238808531347,3819501137640591765,696981373615926277934134157719443315626391,37783490022612003590554,267200943162201960253231516,295004909280271238586569119,2525627403204806843238224007585,113022505378,27747218134252147839396,37783417958417406103974,3783299521305122794240196153767,2466236504464184582819367489963,470287788290532664729211309,105505984942,20771653705709708188292620749050289,1938474340153056681989179226570437772317107,470277161668759962972721588,67797605706495997883648211980384342456,304674249297378478763020729,664302963572076130396118206641637491347901,30992789678531565876365894257316287,1881890119114936044387171766720,27009186215327559356865,3723877189608053071708579172803,102823268804,461828407236833154376339910,10304702164991478401066422056653257,111948763594,301056475002715806500065740,4120019211105230444883934450125,10304702166201142054406405964435921,227301223792641394119971285,3050424501049752422387882791382,3773395998924588214412358717913,111950074330,4129922732009881355041239863771,3793203041324257920268678074844,102284038621,3773381483992414502928971338206,2139382855178826834700954407391,2416724951802412891149093212640,3723877189608053071707773866465,25475964356764217491936660864537059,3525797111177821447951515521508,114095002085,102820712935,3723878399419406515654096589289,2357267556681259363553881133546,1881880445346907620353327534571,32616672055589132177902,3179184781248341435960600039920,46773449806549502104435078530350984275945695023603,2218609808767145331504047919605,696982703330274003277621201394617241899510,297430878405763610013012471,3050428136091370625695795515896,2466237713242430244858865783289,2357267556533577324569389634042,2357267557714277038278685790716,25962752021863400147132925269676541,2436495720376259463441191571966,4149729772933595355610336924159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 860332492878183853894844352855037938034278110784198275674894141877423779697999572167918105775861271182745844327025443581623829809877136187936995372069972936168863786027082664791679263497594704680506313270818227109282707656399917360775183287240084617437214603223092349293012725851351418541294380967460190747421195385960801586259345253703209680351996228458363009858598158321277472185843197267100979738668443599738908414428572659834290962676319782879850369839842110257973108553026314655032499337426031552132976131019284547808697178593204189497758666485584653312615045099578783893378432299984836124993772619657704194883299779806935494864220990546382737609675845747065599353476371062593036111504744285780747765673283552342349832906799603478633791546085648866778658864618211647575670925021702266511739296927833731546130865260268935851261292556564593165320864772809952080457202279885731101845497946155888956527311514099496699851322986446691842233953834010313932868446678871460182438233151594730194115664031223710157389396908018880812962853819284512087152003885772465490144408757876205367443842773136059205931393351171886263471428032944977420808065727498268921154871143013505259342350329149488910712813546210828692556407885980360013855499383813909786879849477577340807485302479148556692559765138421082196646168754119247424743922999753020697001504871560773051031145203142999910341207908993460804277886069424115097915635236411187755272452878247920391814946964308492372604177677319287081441390064015974118361588129495514589301367658396018739332468459825519227312402117918017471098704353420509447846306710330764691348451810270183881584191787458394779955964072934402281275636567692345187079145420837185000285793913649179092890110497667397269306022808149877445269084664381181364372893847700585904125752926330873000246544923948444611950676905986031791192211888029261077605739969788145971949090899413439567764105504503395910069210204100390913462735253399923991366210969320378807572357665256000073840980043768683697985009829417852424620807606898917161308790397561093088727427865263996049663437078346148440990994930482641986431885767443381786882931187047527972557147651679041545838614846656255417961253374967719984901498747506516179504698544179237376052300313535738347866521356915944171960814325672345888398154408633227262441716827622678218671789404117594128687169218076620995913903241602068369652627515499079145955670581352679002726588774526472430283456154729432605053690605612883789323595486811656882781351050173013599981543650084125134095882564852355519816773621843026913553973634406424522223965966633016610135411722696319477223478003795587990341748494545629100084135791178006294740553495117327919204155396354882165073705698113997015175624433312557362189114778799495588935437895230020123770965405271242695440634580231546118718459589451117131857951321957288299130218689124530081625428067376411683570685659950823608302773863830517533473730886326258065663951218585146039611565489776731342069260167258440729658506212099965068126985413739963643082992739312305875116764404865000439206765944804378965368665229194706639458164824625206659214506003960095593322461859027542867861479006725804387147599654660727396097526630802621951734120028612065639839604427815243712556608040203859492158463300456254161237818136704080682225414083461858655694621434430376835159466011377680353521618419710067866524949506679887054464261490918141819145205688542269291428221094641814292383956733099797122274248737850930510288133436454411626665892934450531740064273815839024761909479673017597557502825444234547449998084808006425264937734230107548895757083424751125555094061618578458108050747114509794445420277466430072926439223067221893201872399173617367198990838898635563280657899524062021601628773269358958487673157758800918849111970751239686618410869298786293056774117704075364287733053097634692518795493818056604834668632112920871316268772946059403389541017872194647503761112294980317600252499113086587751439186587920583397135524734867945071988635953489422956970965102479706108289165045708690563903726392288287475269718875578007713921360547677588053457369591660392417536906517034853353345107707943800602611774961094331432157901569282961052919546492470100340091026441430479752204661476540611678155418208567298)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3733781919733707583244231184896,295011697718145550341771777,696981374102783336584288512231770889916931,26043228021892487421968038046601738,2495908377567178661045159596556,3763492480381408740881655829005,302266581756288516842918414,3050406367162458202950262493712,2476152119350389026202514788882,195869154644657168963539476,696982703330798953933988280747377105998361,30830530399284500837764638853992987,14273604063897564252413420498237526976251990567,24989077542822864908519858592584235,3773395991840173693417729036844,70456386216624323759461067773664432688,250275686881884169804550709,372358007887384040822149687,115170382395,2436495720376259463445487063612,461828554846790351815905854,30992789678531565930422283925426751,3783298311641415349487571767872,30992789678531565930457468298039874,116242420291,1938453072505124126963317885601132298506821,30506011840789780536677421177147975,479948568225676996370371145,4288379048182891887777912721998,30506011848043778176238361639555664,297423793991242607867564628,101210690133,696982703249649478249851455884525466817111,479958604479581744309408353,400169500385016218778800738,70457359891139638563532955323616924261,110873776742,696975387951878086046353748768250269405799,1709726168700643953528755985843582200517226,696982703006230821012279327862065770959470,3773381483992360453135567295087,25475914766627096899847914417197680,25475964356764217491943257934303857,1938453072505124126963317885607733932200562,696982703574227489305465605738508566008435,30830530399284500837764638853993076,461828407164757958756635257,10304662541230549940045856242045565,2535607095586705433272448356990,295005647204108173386584703,114097164928,2047375332365407694500056957029573159162498,696981374102783355927101626065835537732227,309518217960331654812439172,691534197451419366315262964140858274222727,195868859424670205243167369,227305210955793596409877130,3723877189608053071699988222603,101209379468,276871759909884336914338446,276870283918123871910335119,3723878398533908688737902826129,116242879122,3733780710070000138483015848595,3763492480676610742045980365460,5709682307678935202979473597811628057536991901,84567298719,3109858921119466429900986946208,30506011840789780536692826153063075,85080734083956028483959120700346536613,295011403236850093464883878,25962752021863695313052498836361895,2535607095586705459660727423656,250275982030031238493868720,619653317740454399350414188670753913936295934185935548,25962752060549764298616000473764591,1742383309311372746164422567164987764904705,102821303072,696982703330828645146361929322973008728868,696979375635865440794415236090395400508198,92083836705828144779716805255492462990464946443051,3783299521305122770042350048090,2080014525801965732134944946546010033034075,19797682029174297879312342805287860,25962752089563983969367094224262125,3109780340941191465814249509870,421299790298822891956089548949684917254415062294704552757855425521,2050260844347294320652125508595,30506011840789780536712618435154932,25962752096817538850997489246409718,137590514057120645568220335534765642751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 25739122892391979995180160724409398497562516582152200101746983236886548603235636106162228166643825777125614829937922225762755802120527704917400172805426214653715433784989141340076648678193101498997610096425340159668554328031428532220618378344516218572488804841685745126546755803418976528458483307704049131077797455848251019340043876457789222120353291075558829975312500804388495942172227286882004806397432412142433759803529590579862748599668848536063895360797833868667530724614951235527505334537755184621457049502474242367699782535772074382870035235027441309201597027119913453232791819363650124124242888974259528414599623964196896917597908397290044470010188940383167100761824391282713792858463201664636551949961574188276313173205934295851956368545725096903293488742356963878209927681358162823362500176301798527201408056527052274915872152041803139034489930789319134225549559202065191109255090250921755933415295683657425484627296346376329491863657090101423804454503223476552943547991352789808387039432933341616593813656969903780882316436229218086284020236419561545699928752264255345779811879413789554438634107278934996592318074449106490663356088711671959132111795924742562029697611495620560549282949786225826043997556881971391591176768231226158355841907620545937133160732337915809295332194492472857402768212582778748129708639725690261719959499478569949046643051281635205166245373279288946091119372496913231176784346777719562113024256121133300627616611370415936263761282255299673519177320955123215442403145710966453423076276780576796881753575782000866051473802898215397430217950771292149801530785777253726969369405850513852545296094960108447005794151034618317453248917176463933735564272895774538614800967213231851231489554490140589166340607385322105285410594922214470645167104431878274972457478129194815750534298258299642714784744956771964938682137468769810370243202277036265491415851745642742064563854861750662912139595964471246788876095123234733244759440291865456124855694068923446486998028887533735773740326989116146072153733418434428951594818058330006135360640972865361334123957769955415677429476301922941513960319181431201197305059679607834639341591347342364997105309107134690050126747734729281920888813831341282499423694673383301938266796369151713868955300282624288645885547880444171406924639283624896207656283633576308029120447405488409084810757448853213577571689723825367131170919337519951504944792630426226200324973461844513054828570700334350824165582786339261638865120508926730975108740610636625154206802884859373933593659128367287828328998280191103797565740215467205363782375774520584029299753072957279794751302243817984572437032880386785385922945626358582451585910682467606328854873487204563539123868890078513142317324409065130876131303471636358259094248502956911155083584063820710642294357639143756364897259907951983342307608503278956658600669277963464734621281825891477633582937458335599561607338120932621720030460191949198271412520445979497822198940379381555843320028088669204744982786153664327421367122242811893570256280501000388598043950959145268661406195289957292058401282314979556826995355157827203750873120326682532503170850289623995182567942483779219395951198989879030524791227373)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111947453450,162184964378319173067663356096038966325,3763492480381408776077034001465,374776154674522877107835963,3109852885197285618142229107773,2109671086638215580390232003647,305885979580639835958940753,114094019786,113020540113,86176994514,110873253087,3793203032468739777818263033103,241814238730091270764696867,2080014525801965717620751525415156205393228,251480184924657298249782605,2268127411667032521142139196750,461828554846790343225611599,3793203032468739777816115025232,30506011840789780320504639868671350,2416716485041508486718147040636,1822468994867658184605565195646,22068053988433240810515013111551360,24583548243775866126092999677253025,372366714822651027402134972,30551267229869704844733,2773151323824055724554484061630,30506011840787714231125196656088520,51427093616273563339778225054389232378734015513556555396453847,295005647150034184015812056,5397335743342004957008384139956039195459458521,51427093616273563339778221066705245023986396802135374555420145,3451213831409770748964562383125966819340133557773396381282029427660287]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1304686876742145772716063940101384992838226762492277443289599752904951944644302513290518704429453980823281195222502138055608249853005425812310939880334017482019903389866920282969907101103788897371749370255857541415940878895169239349649184750515179484845033522584739454594906585851313638223322301756677830228717633765179037878239136763670665058613120523555376176230899240966579254705331399732161896507258117815189096126630254641809029942769645121912370890886395148408449468842246743150281409730262990967019855180345961290091161895163634872670017766881045664139828119408708977680014890805728491418487568965008490099751203948910917236094265913080103639578724976420467711371990259736190019933617745535541499752544645184173252350598626350296900481169882290272761734243480230593924555249372904781052469724595411465828433217307186151850431178143204099228839322008641888191433976119223503135663125111599830590801030209931776689831190132128711212007582142189427169663693766990769437685748736759303823108892191886707711731341272352456680054831189264972081716695878272714888771792120498612137761678456002965954342386565849396165937786908321960591736562167665481417617873916176071963249939622040795082011333409228079915047552754309767193337095919891865544595624072762900108132541340759519201707323574502640541561182306138424083789470469253488227419636416535493038977243216836733749131803590274853583263230871523110560187328993170100715698779552610915726222926032156585454671294340940996773781594514888418086357277875715206452961737744075039760101860172536264748773571909733137680397113668282222428325815944895767981916526987727009246367754512705127581841683466788302162594922454969936957055775625449345197048068519461861078378690719882569162600379536412732785756089438904003307288579738620431736378801536637369655407644326969866280616503944814643727250969760402912770269993260703317961747808511984181839602173074867451407910568576449185900585743852312874433013162678669534971666849250948921719735514397812709303235645713013508246340676600827952586847103897633501057483667390614814121536497368628010975596568737900827558453429556646311310256637876618478091298704872530181434434956103200968691645013824939217897754398505400008345840974826298212547608579515940633289752401209592164171183113017470842849852869348619943714362910210884665887296816280240520668755349404742518306451910786156161063256789894531367422493917309220526019975000449171902075757868839024330675740171520372404604949411427406382770090510750819485943949994521185179015493452845066472638941365987550103880136332080346668185970809759164252492294421559732968798040958281889294156100636195974763186791673510257128800680870431814357501717596488572426883127121241252310276810442417241721034241417935755218772882809588223596812700325141096963711825932648469729200076265623255789459105449406796630760072490234510071301754068866072535326903340833661447822882385939342139460299624596003320229425974462007160982183628230486514458971308)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [67797605706496000835523644320311875079,34831632655246777521673,25475944477188039748974511996179978,3050424501049698372594478257676,111949288973,285340734711801393967175190,83086648750900355681845256572353123866,84415795448678549124482310457865508382,3723878399124258614864468776481,32470161148251430589987,84415795448678549124518348053125010982,454574999821002989960435240,379620269776376397172643370,37192743583977506772524,3783299521304906568672933287469,114096772664,23909826915584906827324,28337117550869238257214,33649779844097590302272,85080409535713575534610490663407588930,23909718829193849738823,383168100815253521239532163320635263188547134939371081,34684040540910610683469,1897367391497196846422212723226831511401542986215146325488199184734139684964701776,33059484033738884519506,288967363785980987213878868,23909772878986988361301,32321614270791040505431,3783299521305050712447506159192,85080896432399606458278514808098428506,30830530399283615339889356766090844,256314707179050564649096797,83086648750900355681845256565642008159,25962752079892577412450068075026016,2436488466673677744489534002785,37191554706249824999011,3763492480676610709047746139748,221258367996216803391903333,32026394321216353146471,470287197922664710911759977,30830530399283172113628429471356522,459410703171527897864083052,680637185043761743939122031412482794526319,28272909928323850614704193576543413206749373900665343269915167265238980212,28272977316672187996761174059871381489898832228620990224609482839176943222,28272977344649984174100171068078086761799659919493565106137315668122834551,3451282953649171551003496818706343095797920652145961772574053626189432,3451251682433963015520360987681280875231030244760427385202629556999801,28272977318318696988505607465727889150136832219487148681627171392304092794,28272653787438149969428336196747716165966247201716501779743167160992044667,231611678321573300102788568702702876533395797483086379317370341707095733606012,3763492480381408751883483223678,2228553225847157128276899796607,32174472690159508330112,34535655966783267247745,34535655962384952006274,31583672463447323907715,29517529023204852635268,30108185121534821668485,28272963882771977150706980300690169098668505540194787080176894062143903366,340930363327552033328273031,355439244482730615270086280,423138205676134613663028873,285340291935918021595534986,2505817944724565500779637282443,406213243949297436000261772,3109858921119466429905282438797,308303240906033340366493326,1901697158710340250883289224847,279289906697023172663088784,297423793973223807016081042,1257898213499540007081870235283,1257898213499503969488221247124,3723878398533908715125376587413,30830530399284500783604893213955734,3783298311641415378067088447127,236630168396478300677392952305434891929,454574852247050402700891803,493256788495342665231177372,493257378863210619048629917,4090253029095270880087980480159,4209143638755366494641562392225,4129915477421837873158001596067,113023030948,105504216741,475112864947218479671547559,475123491568991181428037289,106580186794,484794898125908214825686700,489619974782594029768021678,109799380655,109800363696,3451258265255759402188640162215927085013577070679342959603482172495537,3451258265255759402188640162215927085013497842516828695265888628545202,3451258265255759402188640162215927085013359193232428732675099926632115,3451258265255759402188640162215927085500374708207611615862614589347508,3451258265255759402188640162215927085013299764855806570348088524117685,3451258265255759402188640162215927085013438421394942997012693470582454,3451258265255759402188640162215927085013458228435571563097091856570039,3451258265255759402188640162215928415215148323611124609844408900556472,3451258265255759402188640162215927085013299764855806570348088523986617,3451258265255759402188640162215927085013299764855806912623862986741434,28272707708976788255024716397696791571900481689510445688268488028299105980,28272707708975181022729340208872934578103331682161071529788867889813952190,28272707708975181022729340208872874680430979974089933705026638590021211839,30255578934535570724544,34682797512225863112385,4863953572553266884,421287737797594343250045477400070337428165022339571392574928623303,421287737797594343249822410057722784428388247779600052181456557770,421287737797594343250045477399404668744973174516257443787721578189,32470161148247404025551,4169536812676645655879899420368,295011403236843491831715537,19797969280834683930489893802907347,2416677798529620899475105158869,295012731564541987458782934,19797969280834683930549271726266071,897986070980790432665326748704344868022670013302511324,28272141500726418308336619936834799828483328940175792105239573505720620769,28272411106775509852117179882916380649331540244253058866997273473611896551,302264663006639271734515434,2436534410725430145565474789101,25962752096817538851023880478267120,2416735833167861145145346496241,2416739461273719756116578146038,30911630250966687422592375340832505,3763492480381300689674971223802,15543085424699097535989473044604898628834371354813362651177034556954076037228993713915,249912064592538741428264112508698924796,85080734133505068915752721102109677311,249913038346299138246847887147439757058,1897349296995267508197848592732656990231671400790645987239631706142266485084952324,460619628919076135833966341,696982703330828670541330989334585740629766,3773396000105323967916475684616,2416739461273719753907621893901,1881891329073773311748234581775,2476177510334501916162689406736,3724005336778040008708385937169,2436525944407211570107343935250,2416739461273719729718365951763,2238410805652363463629657446164,15543204034703124426004504446321988231323503708898076374804788072548884761326164285206,2436488466673677744489534297879,85080896313483610685307660606423373592,28337333651061303842585,696981374102783355927101626065837685741338,19797929666752836502499743209002781,3763492480381300689674970961697,277154422952952319775224271699651991332,279811905220486822755186768686405523240,277153449228916991009379161167478527789,84416120135610193865603353880189966126,10304702164988674459872449950357295,2416745504574418062178744145712,3842681951956134581177951196977,284123838835811646958573362,309518217960342649125508917,30830530399283615123716574652307255,85080734083966908521169726188792747833,279289906678997778231400251,3119749143249679667988829706044,231605383173950818782040710094473805525339161626229926397769990101067307063103,37191933081186291554113,549962108708018707482251286044621739857730,36306615475246240864068,37783490024808610928454,10304672454428764718536550725424967,309522350535433726526887752,305890702469599640033040201,3060328028448395935792596391755,3109852882245806566348700849996,84415876746691321939933853713387919182,3109858921414632362678089488207,26043881727984345999176293940336469,19148892559436573398894741836928854,2268127411667122595333709862748,2832520458062155433599218325342,26043881727981984815934859117729647,4549874753373461475668332866597104210155804531,22392978635996709780170508754622346,46050177268085917545687240155212288596409229685155225269125714528365123473,4040787420632753455921579235219,1125473186273193690495435806302118689965776031868655511,9612937585880030404177053209725538007038655396531092527007,380168002392596665094567311982422365111180523290695600,28272653780855730201803849863690441939656629576694715187995121279066085297,1812557014286535394409430161332,3451256621960987091125248178334279740156306741954285496848325295904694,2436553755900015493231129434039,11419266602074200938909577917991763968499259321,231609579934539694843424904087607120706880239178668331544956667473112767829946,1822468997229237788991648176059,295011108088942715088803774,69999967356442586188905346090877821015319593601752048826631703311628844290557894871255901421182556103,2228552016921805903403476981705,213351398025643988636217753900086695895,85080896432399607344587011642351163353,85080734133499023252970383310096603119,45677323562231731524274072920384882694458347558896,84416120135606560003856193148674873329,116925840668779913446737727902890488277306396612594,117296746668365728027445969026952596973832979322879]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3469724735238900806595425017529306400368011653739346141073080502960692699928450486345678578846898358183279247115152286574054090278595320823934582681660654044772571323892495077782387028594951159392678351270226161751490162712531277960889602730675683666703714022278296909392016232021257737839223629456437527532482660861019136445163317750258513878499321703694346909376790415421743558269451068335875317602668765066609694126095881914306033373607734349852291755590720904150860607351284739594464874856956490535673244649990455870590655209974280784809618872736223286291866153985922023270672922054662330780404017994925357223022013597184845885100652101535881018206377865097291144981128390087694182144596319186596841935937691233153727789878741308813208874900296269779788283861738842734881555697443424024635330656967960722576630293165558547839070325924452225544804393251882861932856487002168488758049445179350307922560312145445328890490397440082789471154553482914427114185182562209347860676831037046311411024526038615409142783199158347219605161677717467582643941261654020140781658896401872785480591250763035108215307007932070359534536236612583437448795113033082456935450941339460538670787934373332704054593684654247829732969536092854950996372479620071723675554757079659598110039775628985615621239852926850520112165398614551599640381003927484768556013221011623878391458635837392743741825979260376598500269785159896850476235734285558763599191164951413173339065265186620574419498534642664318989309513367779700105483406934986083983316838268352637415916912398062710496818901939178580435056814648442167869530996858436652671607748287667240492857094805141717691132999414869380651895698578070432702615236282170241220749708059182309576986159745389447737522393496543356150073322236990290585236004633928097955017354296511458888577023535382221733237760460775605631267939048508691800271496416464145066971256256344776685821353099363775027397509799116860018815517367967661388031985040472512344662673444423341616464789650665989685844233474643972201689593995735956343291905968213471712134597544359682151437494801193323681568956263386276257350567130093981155798334909766013955801006801497875346354328511454235760097744098746804507511331531834503515620750564396179080759233271252303056772619252589748791855400893551729811196257283908794866708367001910361073340756799662802636935638257222758981258026996161245727863738633714636456252366387326008604620464648481546041955005433655667120456930208421612019355362751349960459994171999935833112012301698603943612721649861535935202781234685761334011315065268843781407853204074371970040273548042526697542409982990709508137648723706052021733041670017780024199324693113051025860654684894353271837056881585444523759456242313195775647113490597214624858474942434632517110422798760262544961436507959584881439760617103496195824704055824403042686632198005793726789905244056164972204708545893607706100808549539964141765683012051261619437863180760262102648853988018777178988595869676624317190535135305371743332069818765749643411149320716821936163946735995771984216168414152511384817046756966397236779520419650638117911729541576448705360781721039947962160796242946716950476130893687019168256833377355374023347657646259331239531157389873240897653675789507863137591832071145770780572990647594772613934058505494763893137072015093643458647073864538302508413821245099312136205503733438316135862563307243807523401893170139243519527399815176634846253454237790585585003115749119366335313680435080796970894012955515731729322869334356060980526223795918653438230448396322544508147762385593701116863536474882187848040045971743840738345251331203293007173440487012108602957445069836450685021989045879507638397578721118311666123691764)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2228535091960079097015898347521,28337495925805704812645,2297896001934901052658784934047,295012731672674566862411949,1897365582024313064930263111299521181219206480759377025309209716284112274111568167,2069121502376488532262019579972065099389228,32911838036754411624751,1897365582024313064930263111299521181219206477435820178730241440328580095449995597,2337507670653596706381431478607,295010370201160965587343703,2228552016921805888008971622778,85080409585200949090504828480282990995,1043087759667712445136778169544934517306082517258179074486016444466193483121036957308700039625,173708455064332487815599409897475867030026016871768782527121834910764890036716,297428516934256610371115501,4708209471833479875505678962369862081604468009091080362495]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1245929980630458966659643860067020002468917680666085309686117189225590229349764898782216218828806153962510923601387422528619877576189677768792641785724853019122086133640081184286958325277854096058604247661594407829828978578451968515954410843916903985370135832491261518619248172247009294858341926654992808991135762345222237859875668609842605650365267982914277836741300329986253359045011381731297606247846246490368352929895119797536070899892785605554478601472689365439006698591683180814457418286414753501998807731559382649225803007556235480605057887650901639191230606498423644960723918887621574604064823669113772238804648664342888743652386894210914421743341487737274944713676039832585578242870698418416170716255237349474335240760062916187507696439679909363177748049686613139072087046103671587633336795095328922251411176235374664403515144230541852618920587240217195699449453894977304392145101374518272795583756175421201893602724504130437358633188042154856470770214788443848873731808706740062240381573579467012466739469718337840377281385305972063812475777795271607118504078005071781071468982933589489688953775157455753484157743484646812353254954158471537135167729491141931450393947340386298080633737518449780397305529395371359457837185254804021598005822835202613125678553345710990374387070164241684052760750633193362768758429785778832238925234991278073388879174728345199127561370875321487694347848336554574620667776844058658055139564252438318634430660284116573007459167070837133531243847790773424747878231668213781048361006606792434191740118104663023518234483952504396176737887108814305515022196243229493365403274256781563036530176900063571989333105473702816241916142308841813866302020772110584745402162073711030589636793670088825913771396845279440793785201801759541536454405890689704111225490876442487106040191355774278378168335304236476105440952867912352084904565250536879801495570092700117890137950077762752922428897643565340177601114654235626293820957431948891584500333454692775743474056636096271154486491454713793972503583709193242627805282213321111362354935610513740232196195436283812119049158013212631796186064897857020174937712191617610227790103312460783459385984470771600592598658026042277870942129221599070086577684799882862553637769816100918764672110388090453398427275341277893586958288929291911755969258247322400449935637352540605835058780743123187622274415280563192481560125815417827502246441861832509247728974757201037782450126510757700465083281184901732164169528699700936655309678123948971255038422599293099263656584379823132341073312181516767203301089839500815059689435751403050271179022351490974316020072427008110902613578845644022973451829186464199994681312099670285474900007695407199457571574649880713377895574217889542722071255597089573119168941893498903580342695946545979316087955081688337405389421737819104370674391007208028966645534354)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [421298785790905728413972352108271025901045211827930051834954553935,34831632655242214120017,277154422952952319775224271699652516441,231611346889464004344057816919983799667244354808737624957217854985237748423266,297428959638095568348846696,696982703574217583366856150860193460918889,2357267556533577324573147830896,295010370201167567220513464,25962752060549764262578405214034655,276876482834883922386098940,696981374102832883207163850541287111138052,28272950381402866019759522546820658165502644739088716785970280521339935606,3109856503562993133419739552631,2228552017806835285577062620024,27156489905753658497915,10142403264407387126731452154551164,85080734113695610434880810926968806271,85080734133492979066594167933251492741,15543055800921392423540633123322906619429654016118672370687448002114074262091502885770,1897367391165724344936128987781350096292331863191359075063014504485428643967179661,85080734113695610434880810926969330576,2268172147088005049414071229332,276876482852898333780482965,461828554846816746537982871,3050424501049752422387882269592,256315592730823900019006361,229723062631075845329591194,28272141500726418308354578868954321963542215819400209790985105606419323803,231612120127702594824800480040647407090484133343728076337335312449747595729820,2436487257009826217531498339230,30830530401702795144691920592608159,3050356800613450082206221507488,3050424501049698372593137064866,3050424501049698372587767831459,388084079850297963568536488,3423140386208717738,3763488853161210035830299433900,10304672454430092956116870290119597,10323273131373531958878941419881065943535282471914682129332,28272653800602989897020114029125240607471221822879649806308697464198568885,261155133526676654541413303,222466703393909317098970041,257528946742000473762339772,3723877189608053051911195859902,2227012519653604516969650643044061765901247,30506011840789780536712614946053059,30506011840789780536712617361972164,35273525729731649313733,85080895838114635599865756829499792327,24989127097901136677734560738089928,295010812923025336249752521,3763491271455481086040912337867,631635859755516942799583184777927449517006,28272977318318696890360041970948564398763814810784847231866396760656485327,309522350427382521722149840,231605383173950818782040710094473805525337831992526518608487872920530319743953,28272141500726418308321651602217647712499930958395817624151767316906286035,308303093296051953671117780,44214974365898902536844484252674918008472383724502,2416735833167915194939288624087,20528215254729396253992505972136920,44214974365894249751705042562472903095274088569819,305895130138592277502958556,1897362869031346128745509854893596310012786881824167651583801444507056504990768094,8544950486745316900096525023216309047157941843269019934644722543583866718217969052131098686299108,3050387024349290319090063023077,36306507388855183973351,1938474340153056681988588876679491552418793,1897349296553420942269916708092014565117117396903559910549716914912057035779906539,231612119898528242027747494981952719654843702688238034482631105930031546145773,3451282953046373613003792333890112868300299116412714115186236635651062,302264220284781517201021943,2228552017806835285575988616184,25962742176372263129407868882033658,28272909951362521355245337156988523724644622133026167591779068144954809340,117291216078092031598559377525697323479613011794943]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3976594597624645756421428198621822752538729997039013666219558182176499114231378793249999415347863121884009292821731267456104774983368699569753705289584775813442011262713037786000287897034905700540636190389802761336715917426552971721233127850932297512394592365194755766781950211240531007739536461195068755730997077539783042039305285724673422190169962940922284189207145414425619192702139609158417109528017855181788956861510381475879803761524186883236223481931015739742701992810133168627779515585942590749047583890561141365554949624540257536429651885479917169647654242753370295769523689334695481307321022236530349253486918853916240878261686561197688005576317670860646315415634099220075017108416156312985503677988775882313738031713161495883157216668178836373681412069288810520267824808933697130913762357593579482691359510955907084138218421914258330151638492844714105584437122975212782600606909670985097192859836691975844022511176121066309850410200970761493161615140663907412514979429276810183713991587887154828672679429498009416894545030620855808157149344613714065497066885738387179747108626108925762550992746352065040401398078066007909264758889906509538441138684498272579392614937617877179657030132599005948101102557366957652621351947347399202046197185433184725026118966218741845381418277524550467153535410289444630897406908425868763735744470721352022972236136737291422257964980494955177662745207406261747963169263590317929931226351371424656676056753957662764841199700947905574051577651917354213171627313445271918322182018848716936529042144143893493858913610764577551148053311716114016579767589804507546043805094946060137767649405034696060776467612528776823599291037782989265665319712682575284530094179048604898498527332379405321793896788503573874230969354279699712373516150638693039320050855749835054686871234717269116063117894037033653729511990486628747007911007747790744885907385019188936795839191765563866672219735349079489977286875753336055872021560721243574988618585986491843113134171661524699410730456115356479888573598145061233363716016417462812724743605745589119955004395161458659557203046473215192245479760236397579832750468218175702094628923873061743461787460349859932194258472010073242989285017691212126279737024469914938442938013625813940963972074770079102140130031772324527384864985779498930097419192207895234266836687518539972822851133143637584685925168213040932396486723513162923756000345791492785353203824049182818880889682678316690436165706938126640468063990927361865986870449799182669756313050658012407967389149245160190309548092169589457485133813855812461477219372358227928841766975871715957271280651114867765580023869848523318855107209013252629509915177950831976688362718643272126441674683034216645126891491103189041201333181418926294878124793767744369734204210985125913676771795437801896075873944591848219918983474629659847470582709700029847674239759058492853926034026656858620755300505718017779366050821678677967780380437076016405070593944369091025105245253538628080999429862518027706510848524577420688161521438713633469364159939534291771355298258012709579690458795211052129683549872580540624787326379735022266188695420)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5665004573425161177170812983153790784528587778,3525934928721257509079556955139,3451282950837373252551417795612181703934967766989237131017535291300870,2228552016921805903403476589577,282916093842033505268505610,295005647204103770776640524,257528356446190115056557073,227304768017763046341254163,3723878398533872664338930375701,37783490022612004641816,213351479115647768475856320331592932379,3060342537476944929570284117020,1897358344798378671118891163939907201797611683823036528707377820221939727163890717,3179184781248305345582339824674,1897358344025342620608676897241779343005753643450490748320019682800738131695279142,281709381649664939238497320,33832128924828120125821589575048233,223678285904993688700591148,28272963882770169345407188936630244288987297899463369231135573864615418925,3451258266662247029702372175084618716405050484915996526445586571238449,2268149173217337386396398394418,243021246520722781740604468,2080014525801965735761722369358898293808183,3723878398533818623346989603896,3723878398533818590357076352057,33797822254624552361021,276871759909884328860097598,10142403264407387631143408124042305,37634654943364911504450,691534197045582963834190747918535335124042,227305210955804592599899225,25475914764209097524518883861437535,247857539806734889492552801,37192095100820371840099,232140323001611659456945253,29518339688731844582504,28272141500726418308321651602217598708516024353794789215948779491582975081,3763492480381030368143943834730,276876482798848542256012395,295004614078322860752018540,297430878387744801109089389,276871021877967608932834414,3763491271455426926295272299631,3763491271455210764510153841776,3763492480381156468933510470770,259946208121428378947198069,279289021235282238562311286,302264662988605082016062583,454574999820965605759786104,2337507670653596717376547757177,231612230366909707463617965112066487573960525211472650386010498682305564286074,3525804362518949643505245527165,3723869935610413561351290264703,3783298311641415384663353433216,3723878398533908750318340185218,2990941722028486155076035452035,3763488853161210071018967538820,10385752507535460148077245159087239,4090256657200985375872209493131,10304702164990592434862950156377229,10142403270453049909069244167625870,10304702164991478743359784409111695,33832327020622881016240913838644368,10385792185693475230774514389130385,10385831800987052239343518724267154,10385831800987052239343518724791443,85080896363065285472934564519535352980,84415876746671973370733302711711669397,236630168396478300087043061359214992535,85080409288071160260177547784528469144,1043084775849733057736851762633272603986463411194475176264269984902856507721112798440757566617,109617440305272269612466644128948348147298585484442,305890702577699229794442395,9317956058758073430759218042018397655946250032988809206946,28272963859738127861828732043579163668697500166559881618661335346760293540,372373504827760416759913638,1881890118967272017599482240259,691534862065506381993547226121776928300296,37340497948865331535114,3783299521305050677263940295947,10304702164991035156725125017771276,3451289536470967937671775993240989305580328828780477384384117539773710,28272586346428846331275847411079123602412275047347812526348081330242985231,430393531643407235837730065,19797890041790804217986280237178132,2476177510334213606610425715990,3109858921857354220447924034840,249913038346325734467305451985453915418,2505892903733876423708277284131,2436487257009934310518014188837,28336937351888429030695,3050430545678850488930243747112,231608143926412719953671494219264563261303241977230534840876707304568255847723,253901135869125508853243182,3783299521305050719057461845296,37340209683300512242994,26566049920814459690292,842214022592261031821832841922804575645895958441634860239021218943894104814312439461484851333195946695991,10304702164988674333771660383984952,2436525943521749829174854393145,276871169560024181851692346,2505885649293406934004113481019,263573280728146656814144829,631635859755516942799583328910709858901312,25962752096817538851017276697386305,3050424501049752422387882270018,4107678716832423236,28337441823233595448646,3819448340680711496,22433835080338885352778,22433835009961551174988,270825949751560991858007374,23319422911065019686224,275666374730075200696229201,30911650134177464061919854301977944,2832519253416520878227651763546,24339961183164980852353369560456540,28272909954657346947742864343247551971351577602294515794575166347710733663,231611678024987552062496873394699425567964949739151117196764916384450775260517,84416120086088964778120943507185507687,696981374102783361971730724138983559175529,696982703574168062131423673033407901736299,297422760703314519340653933,1822452069906255648387078724975,10385851605610567035968202602880369,279289021235262444668558707,2505817944576991548189960871284,272041074794409176534130041,3842681952546502449131768651130,696982703249461283557848303131328972660102,2079960525695456534581293456776,85080895838114635599865763428180499850,309522350535444721643167117,3763488853013491886679827848599,309522350427345129734839705,276871169560024183193869722,162184639830051325739460424228714716571,6277676489913379300383067199487457088794245447354832756151,31073909396492041102154636983475640,3723878398533872686337485446586,696982698705854903084097495614638875647422,3109815400085126236027799543231,3119687488328099291270843735488,29856974723799454220597860818656706,1812555803146926324958976581059,295010370147117773816503749,12549966893952705939922378868095781763287431352637968794941633213256674964879954895438198467599814,15542922378581501290056842746357305943855373313012106481859128155782236349596960955849,257529536695491077269888459,3525783811222792113366019251660,1257893375287558382342231793102,30505942506474107692912768907484623,3783299521305104727055732284881,1897366486208743358696530616032246849573566571125307507696075237386338216265031122,15542774161088553840314512694797564843076885477853338788933654835021222660736809049555,43401632217767102988249647407136364068840870772497872054010728991764389332,42959920451572506905853823031950634439883999798278967314480327441441234389,44285055750156295153041296157507823326754612720935681533071532092410699222,44726767516350891235437120532693552955711483695154586272601933642733854167,45058051340996838297233988814082850177429137381418180855374862042694852056,43732916042413050050046515688525661290558524458761466636783657391725387225,44285055750156295153041296157507823326754613176535097561196659329629330906,42959920451572506905853823031950634439884000253878383342605454678659866075,43401632217767102988249647407136364068840871228097288082135856228983021020,45168479282545487317832944907879282584668354669373491012132335193057009117,43843343983961699070645471782322093697797741746716776793541130542087544286,1043057917359205851626344349661443286585228052365704025121372587093027791126653453267412131296,45058051340996838297233988814082850180088242479442943016113475697102986721,1715311618479564922071091126128692394270929926872399577273522755237640099950799895296863313379,24832019504028528838484380709615547230190290967921668541328975536799215345662964211172,15542774161088553840314512694797564843077063905592998841377402440850105506418043002341,1043057917359205851626344349661443286585228050172960952730650535999145294666326695192471674342,15542774161088553840314512694797564843077063970935189469646964988503263326303649209833,15542774161088553840314512694797564843076885472412144475084775651693028285056186195434,15542774161088553840314512694797576818621792508906081447082067407710152688803625770475,1043057917359205851626344349661443286585228050538693206664294858730585314060704148588578610668,56375556011562765327853,3723877189607782855722345995758,430406665797251917004545519,1897349293682024832917480363089219680602449644808359086210032068996149128498519536,227304768017763045266857457,2109703727635435256167126375923,15542774161088553840314512694797564843076885494191545185901778775639247131196109561332,25962752096824622490822376517246454,164842446616102005132628977885848903161,2416686261453242200233012403706,2139382853850607218198875577851,2228553225847157128277437029884,65775335036202423225638811785363615247011769490943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 52690000398349460417059976061583937515506413986943447396175171897939072891191205260401008226914500351636897969236056838922820866761829029955057919143893632747619723897816054033655126909555241416859910615340404904746512951563629060182862083936921540904009132720279269188853970387643303467301449021899867009000068519888027776148345231254797453379820682760428717137692517543635577512255933163950979938599540206063015329687483106738443972130910684835687256625855428209463842176869042129264542910858283532844249881108905975553320782386011669372544388019974349464498336468593799734660804081088233818022803647329465217202194927417339468705191549267956595322672449054847555146623953564576703258538964662484314657634937952577953856519907569587001032096972319693049798490950417948008214181532857416582257384235685180186603987752699104800268974600131178816595887365820466624020111269365117359349586281203999235321488640342376861279851171021071571991766829848459698183324469255042973342404230257058939276018825869714801508563496790009529516770186152950909133842363362681537412581411798356715256454951678070628937127342777162417743683182726769186899965652828767705100776085055387199746622898051559887980402183777926009873881148889350364558392913004923210771374927054332767220056011616316533861015062196341847402051774921616166672707595370230132321436570168000233508275454200346591688315868977323075440487827745610502439453638541462433719973637715880485064655112426904440814307895988139810472033209445079207752893324886290360651361338138815856927766372890090157446005903828486483246598314505140514851540128933146701221774474788087581604018460011655931529790491834226157670899039060755104721124202319826670865060745940939329011491264150444328018240985407792159595153753262961605918126950442969188639920119826461671413871880080624901775381733789288340149453860946657173540810071072249651836872724642980898529008953780923248340737731808260127271525877511294809408874151053260612248887066750614024220277794358270439038161053614105388303637407102240256250754002242370732853797752415742138480613172883593911326905420052352057085251855290446302656209329355171744063981369420033955548096040026300642476572142927320928870746688827760666811630975283425136258983389170188774777217298578984783000783683876205849361945721738864434505549915041456668515308501571793994888271884587789904392682824808535989757231572594487860843234367503574462269960845527256333360242777698741839477921549045242645613124662212091521070236645776255620091097474415360156984382992381410244171181936187740258420561428514670087092881904194779402824729768114164125632414477785211376078658054474331216207295372485910094268217982000039515422721261079379147056770347927080348718541329962575527989819463766403424001658516992845444629584226467827210565634894522205303476405883481838280789062124176827191272389047764362694253520995698346924908468941691658067565647886615443049007033751751638085343918914806590691943191829912575577977176967511894173967305180507424863501594618316471836969599174410289824725659960161669651632906209838125506793697402457778444239566962368297265685786142863249345341319866258062428728155910916267117674636826948756725906263224059596492598011975836044842601973902180669776091507299716418094902124561963019785064175221026897375191486332753545687786027871487666745883367865124832650875061138975878930032125430093958250776958539982715135842874750298561902621210499470087872546153877502464764122921682458878664588483932002618542835521307041533190955139126131934602894236548010880157285354329415683509023032147416202117023273062179336838206037298160554416771360354971377120710410875109451490125180905)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8029215702661428616410987766731988441410575872,19960198792695831695346800077250049,2466271563903627561578576092674,4040782583748739252703300099588,3549170796561997319,231609027349945109145811741991560180550966009485858527421398645582061455810065,309522350427382523064327699,15542774161088553840314512694797564843077063938270076411808527068583016799412555750934,1897311298961005109108584827842187801076615223262878101089736620827460918436077081,15542774161088553840314512694797564843076082509456097190672435845255524332483953958430,45058051340996838297233988814082850180088404817952773250924762589207895583,696981374102595161235836397127579852611104,33059303885337755950628,3763492480381408787072150281765,304675872088404208220151337,304671740017731697280589354,227305063381841007807864366,10304702164991035156720726702825007,10304672454430092307594128318242352,31436548934595548847666,256314707179021970903440947,3783299521305122723869572931145,696982703574217560394166525173456816283224,1897345678823412161076737441811878249308270186257896551332764240906059446949944930,297422760919513692418055783,1043057917359205851626344349663089996640381469104712594464622320317729488822456663188876238443,15542774161088553840314512694822102735048256354104167605548115043164265338471787208311,2228552017807249618943146270328,35126762546024131370623,31731696813386354171520,37340155633507915406977,305885979562621032960138882,27747164064665387048579,33208012896797813874308,287751354254497071139167877,305890997725591199973973638,499298908349729660140625543,305890112173789270858407560,259946208121448173377920649,2535609513881066546688106077834,461828407164722774384025227,259946060457416992473521804,1257898213499882300444222693005,3723869934872273547237672099470,85080490189922562566457277885816675984,10304672454427731124352693495111313,3783299521305104720459468742290,84416120086088958432477013146604674707,83086648701388798739528118722262113940,85080895838114635599865763423616671381,257528946796050270118878871,71786750255154611560057517348058439320,680645826567266807663659115866879775743641,10304662541231287827836398883446439,3451243452299705916166707883591686575107133047655368826079005747093161,84415795537790889139915862780070895274,10304662521888474714002332088344237,221259253493999756571614896,212686865177167964631703080961106026161,2268149173217337386396398952114,298637885547795384210628277,141577467778671487960159474571076738744,10385831787681784655843894825721530,19797979183146072394007623774641851,110348280337824833009084591246181799307020939501246,3179097725453571856390997417663,309522350427358332196888257,85080409060286565959042813732603076291,276871759891869938404859588,84415795448678549124482317057082793669,3109852884902137712962876284614,305891440447455566609850060,3723878398533872721526152502995,303474179122051077823405780,295011107998866309462499029,276868955662447781113241303,276871759909884330202275545,1990845768713845480738013847259,2297896001934756937470709079772,295005647204103772118818525,295005056854223827994549983,1901671768758992858288108642016,232139437972214075796954853,1897311298961005107460267662939155864633408854526763308518216564374300201582731001,222469359995307095705198343,2416686261748444148607893675799,28272141500726418308336619936834799828483328940180628990064418063346212636,2109692848188682590625582423895,127330170115426424526363176027222809920815697358108517864995457018753398107747446800424793,2139382855178826843498389610331,232139437413626983440916373,3451202312877869500522267075301571157018159037710469962029946780426135,28272586346428846331278843489435651953395241836439858782116860104101240734,1822441189131085194763027259306,1897311298961005107460267662939155864633343532276745713688570351287408616127209407,1938410545323262848902126572510722506497984,2416744297419774144175472287681,257528356446190116398079938,275663423809487351804895172,15578683317114184071788833372151759,1257898212318335824243342090192,3451189148037892859902545227794344147200245714832966527206722649726969,2416739461273719729719708131322,2080014525801965721247528984259043729514491,19797533476369583633679354907598847]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 44908849889425070480757340191603497286516056048358104360299826756403694375647394476596294066568326221472641418948566430574939851793120146003308932277538967732146711772145545105005705390690911281115459922070546366804412690135947090936775478057046739354500061047978797623291735741137358815514024492933430155419723810767842445974774689709475896609668147588807317712623711395900382751386355857291336276019770566352779185470451083365567145581335572618167366981591187258606210979999955465926941372352178375544029289903018356464619930659213112171784553684390292843391168356806005473082198614366040455499915131028763666933274863438321652925989231609205918066568429987121662790188920946212811508801451386827699152122815680868103954889389212115237357024710946336289869841547113019061850755591820132572545586519405193559878212006106840133501557914814559316854637448278390351315992499908259769432772693371500511977773621257912105519874405664852045675675971467783883453242021126829379159373260103156932789379806992823826172205336669170420950723142408095859567898268447576647113853901155676068357377033459655303542832154250192454112696003305936989296496280814033262453467249347940289888395526403434452091032739003145547708934087232950902223882480728554580096113192051473291346756093585995955992803370939846797908509028863171702759523837308245437371853859005734615566833560029979875888881100470921843133905670687235831680592562392941585896814147220783540246895236999545363037272557881788303397845031784206516207240177586021397876138229327934215351680422207604624712540868340285330561608453986129266557081697023219252470867901875744948284649314737375834960071601400959877453838489431738864851599818422236586517831310282481509795441627935520726258562514186547590047512712413236673994035991032834026569126631516315133251655805512501749193536740248258014061064135573460703904484941865596918656465594422876167683769993888636166496760757663284797358928024797753690709765232953135020253159655621936545701893811253302721820352819726937913085544916071945729172782978782495894296138686550572119528709299620324215672235703084292233227882233109204874242282028347736848984228562625169532644056886562086432046974755272463143820373175806670388110058600503329750580253964466116391334618296433924028712507458687522081613967563589281807987619018939779069658842720200461856123334593143021191314332887286953013583986443231115221779375335795282581036593543727311987628036519419728414258877676560960056091401966349862161144013073683040477577399194643592691294973656506384102283362915865661338957656931695878737741111150339318894488642242828686532303114426515935835626052306198092158192855850611559149588920009678754122293418397085198906782680570682204282935951534419151828603432896765810579594986588952618984785785070113385785246560807367280211145779161399205741256174494295079291891800534156983952291302769505276318845982768587463518562371140448791035933748102489122586648890633565539313041644788143607845559868572800277614778154546465579269391684393870028410180012053739627048467549767896774965316453766620690322722180514692876343724253449918864800399393124727017914752587788193600792572962268508718769809329952779697833283463790103057385770290199339819347500429920960811353329184615801617149453415875914847169842517707613437958225979499390819256173660047095931927374104544435925427084571375042833768492368954124166519263070568)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2297839181092961383599183142914,29856974723800339592255804840255491,18824027328157957710540156440846340,3783299521305122776650426032137,274495885712890942973317999975835541519,2287990063768834666013166673936,1306838495002627783661404677102453683691539,1897366486540148516266515823867293040388419940066567825385614690994498266891460628,10304662541236600526158422642958357,1897358344025342620609681233519441211927967365104039998112334236546482319924830233,421287737797594343249822415502239275741656234001319517395367501920,304676020473101509591965804,28272141500726418308321651602217598710509704038670477504061813691783848045,222469359995293901565763696,83086567591557429484193321367006257265,2228553225847589487036609437812,2060145021258005580073203572854,25475964284228668315058909844971639,102809328795260567059844127687440644204851441232440995887544532572560732606929627948244196212118593657,297423793973223811311673469,276877220794718876200476798,20284846164660682256897749648842879,379619974628471217819820160,213349856354515998466567698872810676359,29856974723799454148540266781778057,16414573630201612202569467067328857432435204234,159656301661702600685718016167824311774980010759148512541843823674696520782158686853472400,256320610803686895212601490,20284846164661863190820631143325843,12489680591534613516787882594708682994537504924,14686138447473002321983193708699806,253228318989209752806616308317693288610,1822468994867730253194719404195,3723878399419406447471489753252,301050276248127125394170021,3109856503562993133414639050919,253901431413351854534926505,177062614936045133161156394852963016652581011476359248307361797491501009485998154951368887,83086648750900355681845256570205642937,2505867516734332337680407634106,10304662507381364878620179015966909,33751187473852994732888147575349449,250569781867939844448132107292313100502,84415795537810231953065727845861957847,187009079664240866004264039815899457980505099186866993235478495876008714659276211748020455,309522350283232149005574376,257527913670269359289573609,1897367389729716216314730316246698512721537707933410430937058070469491134372946155,1897311298961005107460267712068810025727240361469724107994786232271007825666515191,12683466083697762820072067724731378770450198479965651463942937136483489834431933449853951553970429,33832327020622881016240913838121214,2337507670653596796545680417025,2416735833167969238120587763971,379621450331966111025307911,231611678321574938978628371638753226050292999529506617774719086254220234891529,2416744297419774144179230384394,28272963859738127861828732043579163668697499948682434704434406964514431244,34015257186131936237338379434528975773825940662724603753255364631354024206,1897366488086139683138061390612941172692066030104514221082118428702601660574638352,85080895838114635156693484116245717273,3451189148037892859902545361598827966617911420451429213810765345300762,25962682755250377431154673724072219,46773449806549502104435078530350984275945426690332,1897311298961005107460267662942151212774439905886929426649676168658292003161710913,10304662544862787743228544013279555,28272141500726418308321650506091267251205307391867956105279476597675762034,231605383173950818781770954958127453177164622273685536775838138927191723057596,11330118039870736900258375333520554983353328063,38482044911163515606069854397000538513547150043097614621345956115607503253581271163913129595278736208255311290879]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2444224557547809077964809469205829655125098702714324703207878196433381324125663898708738647034260205847794030590416733790700838909441926648807267327255702874842268070924704899134279103998020302052392179618339575241240087099570663970332976820549439525440214798435068761694040762138822931601996948237988242355914156628516930135512544795412867292756602253518927442689764654237951895538301634226229774896273566005540360204205549113130253008602591723488620464864201608431324276374655878530512176646843027210413007501799740608491780164995506943746480126136119863263392439834153737682104246938739190596614513738866772105454677737596705933957407259001258902048761460610705825561860592541412218692470524030786197395139106929444808640073374858172347672842770126381807072973088841590948245559208348456366008871252939134749437629984535625859335957061520587266758607367138238349761742082154855377119501811406048633889642949970907081220445105755965739938870645495624205690057892057902904779135157547645690669332345582125164197408320444018109038903759253928211853054826401233203204566605928016980190864704643065409681918419078626210139886954924096341483885245355707992336667932556667834319125206362430359123553211521768543237741769613251377469724056697611436879806711681341366635197958924909707727603511695230585987053012081017459343870843092011025404113520622870549782397639405530474836418095094604097291923417499865132891649679244096432331858036135525222243666506182083122005164499587347694825275731779398111708010904686247548820916946023614901267795183889207749594998477425492166155535112681109174990113478588046404431204222849309530459271968993939292604838011295301466762170366240756357283091917760588439759853799449946576400567518523473313776481327142850173416432062066067624765729893482575629765458236360820595358685633823930981313926370893642791103109370079732197978452325654263408867301811068465900308270773764289398954947897174060387998858655039526582842320656814811174613279179991909020082724679772078181015183790955999197866822572565290790842953507504048288890370452590458547785826425590007414263200000989676932045915666205592592873391092085715746348074107926537212296738896324957400986890281936080643949317780543379783099903287009100985211308061954444114423274641398717251741199309285750821432240710141036783702964485324257485912502294944824909213655896753799984228409178474162584822447373961901566135200000928802738361353250973208382331689310832158110974197329099430827741600173810699878346841805606741860074689725531231358226956974429416362619846196419921603830479460727405331067148796348997619485812872246691292849063550390540294732704595536575042516442841966061937842022004282215128876977638972386726234773213368055612592767321981260265861264910090152078895748155662752433410076703282708799706735460792983934314449000782649836783186324613066607931931331162555100557912801219002695679497053495981409782962241002899228681212913890073267662503446995064425333202079938040474481559969906866419552108789430188942213191303155153707406208738206836972208881772663705047208545578594063175894046524441074)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [257528208872237526721667673,680645161304301143414795733102660227834461,212686865177167964631703080961911333471,51426725805370403228738086498201248471405262627875187691102855,3109852876785534289533021266568,290170534095339424681730697,43401632217767102988249647407136364068840870772497872054118850570414596751,42959920451572506905853823031950634439883999798278967314588449020091441808,44285055750156295153041296157507823326754612720935681533179653671060906641,45168479282545487317832944907879282584668354669373491012240456771707216530,1043057917359205851626344349661443286585228052365704025121372587093027792012151233992037311124,35273525729731376751257,282916093842033504995943067,1306838495002627783660961901197088123167389,231612120127679560573433811726488768035393697086223647409011735368285866599073,22828642208920745734098685618203793358080951960648845252616161198622374897585356579498,19797454239743702809986264134230700,3109777922941762106782305297069,231612230461269522405583248652391315920489995601200220975368778477314977997490,1897311298961005107460267662939155864633408871807781998459560384046472592789480115,43291204276218453967650691313339931661601653444923644051110680410939728565,43843343983961699070645471782322093697797742162697274975523682348843672246,42959920451572506905853823031950634439884000214259465496462879248197362359,42959920451572506905853823031950634439884000253878383047169316920373813945,43401632217767102988249647407136364068840871228097287786699718470696968890,107187835856107985575716633357185248641901775760251797213408318709025890662983162319900359613725156028,209388625302681264901256240982506395785025625838915964022646820685958926184296888773714621,1897311298961005107460267662939155864633430652538045448644712212555745502536278718,127326405927637433059856487995781651194485845968346347467454586161976808725307547898225344,1897311298961005107460267662939155864633408873802678677436325260945934348670640834,1897311298961005107460267662939155864633430660514549495804095838671937659561321155,1897311298961005107460267662939155864633408871144060545433117884434765207648215749,23071090406479493722276070411192226173705073131767050363534096187947701020225112777417,127326405927637433059856487995781651194485846013024071749584922815356839677217914038133451,45058051340996838297233988814082850177429137371527959905410968902901703374,12549966893952705939922378868095781763287529447319457505803775948798917547301513526011053160538832,231605383173950818781770954948627424881999942742458451387765527406844915622609,21614088737310196919086473981074586993723268002485259803144728909536665093532189008596,19489294636438305747768312520486366183469239594622621159714780307139412341768120836822,25962752079892577412450065121813209,37217667491042757834708106154536149263444677133433205700693228865890427610,3109777922941762106782305395419,15542774161088553840314512694797564843076885532305829386313264036748182240847878431456,3451222058932557354994772934899073467755410820546513604530320131990272,15542774161088553840314512694797564843077063938270076411808524648370176283533206496001,84415795537810231953065727845861860100,5338490727833624273687318809634480138007632383846682729857831983653723,3109834742898240070094595466077,28272586379339740995770937446087746522431975255453485857995076645850194782,30586943388243852857990029369287519,3451222058932557354994772934899073467674281182131906922834531127141304,85080409288071159965011634803468313532,2379064286674597869600624086973433372005522413447690856646212900144130148017152958,162184639830034396645680959728705971136,3451222058932557354994772934904537924208341886529234518746710639125442,3120133657793421520311478391035032888904462503534509295929467974450101528828879811,187009079664240866004264039815899457980505099186867005862738797733487758547388394469729226,15543218849752424022241780961258974158039640397016017778300257931932855895438205232085,12549966893952705939922378868095781763287529447320188256606107846077837554762886211656755564520406,231608916922003560496791125072880421278320972968087320118896263789943075382238,187012236975522171528939157238198655217410442966115687903161035491983758815304534633751544,513514514500028263705739246529292849158847568604958850526943884648460072029572217882330555156873819388998046156858367]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 163372903803383124155481477159456783400557157509734592764349646954548531745108441557244482478957875632978440008884525518737729208959973182675283278903824275281131292137246137949492861871735249667884297767654055219619703953146469521313255410707807046243002612271717153866675124539454633598856080312693069209871292065052200841470077484767235540902220967404042105335320174297468998144320028669337174051540532120221957731271568970195415611342495294737730436154886674173611678678296188867296265546009290821101219495173121009996513815040684463694409941804913575227768343631868071719357035681923259527511252734299149743544338162027945831241620504551121134296449955519467344724508414558583912360191661595521473609314993311564106787652664527145280616773142931001489198949743293089945909246991487760450042189985063680174443149331564514505027860738545795993174649434671540412971314308308735712806989293746717175319730021281693029674898753570795065542762867039329949231853707605597365205272899009078199587760673875595747502957042259171580372574177541364107995956969737037868714471881399950181228707452805270583172350974554577212728749547007178426991243972942490017247967072941940791980360428804047753737201828349312215385284740831703090539086991956235280791133217742697975724280189907409044147567278727971702763262639387632805468572744133037967732049945218053004599464740572060986779772016366063856721418015154339481632139855470484676904753143241887815639910049698170717449731785355077239828864733397300684413449804284576705600258666585062190715698833464644861981847943678054643873189546748099793352969078510192846372056557677981855716601072844045837715758453085633919250741728064579368462253336671164285841674922148343776250676517123527425561362982779662531425611213022616344595797529685485113993235832016738227689022871081562980260910411499581174487648426055415399712834583185787220787096472476042303248548393941300144276910452383295383094938666320953372923601932808664833398242388200680906789040294686001561860494193827522463380330296961725864960001856715905352355755473683753149149229650577758801478665596921901302304875969450460721188371492596843873740451175754247462953276687184805133616631321863000372558439576888702787770891314937321324330419534525434714766409118886860727291670805911244831940318315922490201414713302718507290716589667219676656281236658557400785687114572587598386834933224126540745158824932093979400782335659944208026815506348972212552560489720228107426216880674949974633871695434871247276744347238518753891097300206817348727698409697693415024979714905148164417336995554048947312006792979934952592069226005973525403789684817830037654361587569087866411327770331450807670020194251452331830332973096343695137045465004613654300228142813658092129104549527490468722978565429811159189913936284059053859269319478310197533127788187921189849202113325603241430652622465367365156390122344214215791976115571123213226307216715266960658669185309639737187151951688232131905020767047376343507091745603760892547691778562083266772178488442796687882295660804871216068810323785199596130831473953776012820793423276228989698208)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28272141500726418308321650506091408812658604599943272584658665698401461321,1377629194755591236724185251129220162790478,290413120931957747753982432491874190918642872491400022244350268805013757011023,1897311298961005107460267662942151212595990356253840984648615595658035421703349329,1897311298961005107460267662939155864633403429949422029446260423214835529169839187,1450538720593307581970020000426359864551844494458258595933491849432895991561352401095999759452,77103905656923706592079835640368342111,1897311298961005107460267662939155864633430643232151394015221381586460514759877729,297422908529495077502526563,2139382857244862179753859851364,24339961177118580614623372737946725,309521760167592153471820903,3451251682433963015520360987681280875231158990524513064751219065922664,3451251682433963015520360987681280875231020341240113102160430364009577,3451251682433963015520360987681280875718035856215295985347945026724970,3451251682433963015520360987681280875231198604605770196920015837897836,3451251682433963015520360987681280875230960912863491011893215781889133,33797732176031713469555,31436548934596890371188,276876482852898336198141045,276876482906941517497279606,280504588657459513487664247,15578752659892632836814064888849529,33507798548936882687168209103529082,1257893372483076767402978747515,28272963882773383515746824115729643244877032755443373577177056187975640188,17282376007214909718287899384652926,34156647478486546852598143961932927,28272909951364128293289596147264114695374141668918866266829483523595216001,231605383173950818781770954948627603331532959182869019220309208705979990877314,2786699488393645719494468459253392743906366206133892242750996240012147084183250052,3050430545678850488929169843336,26043228021892487421968038851880163,1897311298961005107460267662939157326491918022229340329034212887827556672067282229,10304583255039596334212659381970306,28272141500726418308321651602306861582329632612191105803987122189294118300,30505942512520507894598563736069533,5397395635695091684719590361623046948576372130,28272141500726418308321651602217598702533930356338108119537816107115357651,10304662544862787635142154567591384,28272141500726418308321651602217598702533930356338108119537805111999079919,231605383173950818781770969925366568571157957803719627610148718035106010506742,102811064545469847184484982342833494804240485407873300756699734095346065987984641145022840889513616895]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1896189109066630557307053948162883508687795505454201526324260984871470761759925812004565679408563450095778127288488229404156426265344136022837661107209503880268202695093222402514890783570353187087631382018063502553246404734990790450881909311787792349998876132248679966158141838555989521430190006431930877290666338760832042872198090449982217736233598498835800023256784713430880164665817714757224664304806936556453752744214309811604091199040631121942915790502375094667643484148937139949205920383314521845450580165623690267057311285925801816092731620817952434056956671017659686876200244977047464044271534322255928781306523264645319558174482432498190608747861879153921652844927304117453674464814091164801669279598004657873506610542826531663506038727272079605805112073478024370090937337576254176464299712590048610018114450765705922638460587932987278201867357870021677368233340823206511725611283422952051943032949004869507268329874270761058957393732825902851184320406271915638710613199749560039671330225464007255445330466047342388222005091757662544249337413510838156336057557031340631990137842738783590731714927249578766945642035875759509055145010240301206742397634842692825139888778036498775812709414309283138829441949075649548358139629720207430555529662883175049229940502715568385688586499813425837314314414477669318376781443391348243853205755311071798331509412359452559605930536771326216542799570032929494943055496237202089140946601671103381849828357006551158040078508886893126086706676593713079749955941628314866788314475444640876892697623456441671556637918687581690735707054918393293810702763188504039817739375803356995754158439332424140469809031896880485641946841191963205023828970413634693310754315683332020188459897526703881007897115061510834856456499402667628294938712795237883368442524945273141109388027809205391585807996523273696909676383054578703561842550777027562209539852657207332986980079085209152885174182140499376865117108700345164813659493499314463255486249539385181989820270802945181103202936792773122841136458368011638616337767098166885285436116240041105581506102784485460414461512926701316396548698062744084808705870489600331319382079673196601285500585542851141814371173193220194023186467206776098837692068795252108341753754364503693715272685066037951615560205388318403997646209406063901307216327197923382658969989224133796900235549828752271348896285371401586090017974900670590834318841062398167072311771187695630953051227433077795663010810670100584011958289935363735910121891444049544277018974391730887053151753383100928491430523388487645055198965223597299179731597136423262086786608132448305419583675334158102559568949681109982350293747545353954024315369242462470075793846823100168147829833975743174262326452214669193873926159227585182197932449205050953516323865233109802469680580519226365393854440987836351334598070145811653686649996454217711048888469216293010095101398957282631136620696261359490671404736894682096505662181648890568169626907614241868373391825473150831901776607520146457602121877084063592)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2823705909345892060027136669406794572697466839045918973833860220450972376144782871,231609579597499221881338235477820839298148205197496596294878678738270277772826,3451189148037892859902545361598827966617911420451429213810765346383448,1043057917359205851626344349661443286585228052731079510685323956097943519861471617938656765529,3783299521305122719464814519900,28272963846573287296706835858694219923217982341674800970055496702138689122,3451189148037892859906930178748483356288102203612318408308580313998949,3451251682433963015520360987681280875230960912863490939833418962445928,28272640266322180632555438937361786305135305166894813772561582260116268670,305892030851352330064144004,28272141500726418308321651602306861585652702601653395486246639839994979985,3451189148037892859906930178764816909656918334614740344377938172716690,421298785790905728413972352108271025831713314891484682624359999192,15543226257736344411174577012532060876721161428961293037015682707072491845672842471146,3451279651592063597206248358831371949346751297697141782661632279979784,1372138144249507068344175587636714348881673,2297839182273552999923379873546,2990990087325772395229620807439,3451279651592063597206248358831371949346790921456889021471766917424974,298638475933664552598546258,3451258265255759402188640162215927085013299764855806570348088525072211,28272842465922184262353898939974895393563935573784827769097825150301382487,2535607095586146931941193983832,2080055731869835063316160683557780145874779,353934872534008014675695895894258894153565,25962742176372263093376872839817064,28272963844921154021867359459313754957096861356470001757400712191654766451,28272963882772981781235759368160757754353703778764635041428183330717968245,3451251679621625266664544873994854100316992828978793053671074999740284,28272963859738127861828732043579163668697499889254058082272079953112868739,3451189148037892859902545227794360762712452303110591188160164542556131,85080896392775852466333774888106895336,3451274715078391633588487893873809932840328865570757127257625654994922,3451274715078391633588122429196154220737541900500185474890056353458155,51428221571902658932663898630236647639096358189851921269663727,15543226264064637999144419176788587040940801266596657703738430614074248482580564027389,1531978380609461174306931014171848359776297772538814550155796757284513349981665521850959702015]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2133598540830899735664795821755230614454839509832772176318260936572917553189543828578211982392721613617792651268264415677699675574217719929223683800242958503927469758656057590905233573654565551978998053496272911274819338075258663892548865264213992105943901660409226769738456817457221581205891259988297366409280711782540828272462148489036446237117090456740880113353145617764160040903118782204026200081185393534328453849482392971609289018037602923723303399641480680502978017501065032237680482920975654265956340749358525054130186804904233847205657454024071987985937584088604872221738859375584381231883370263017011041604719898881139306414664996377775228931321456739066543623584293185415792742007765852631209367176453257933280205049229821679412294399201668596206836273049797710406110679893764733380083461673101897007586258129295651963594847681902230014427885084170439927216066179035295815178543802294934010074381490965554411042508035447670692874780810505462709637854053535492314516459457809080372433590470638818227306127638045957421588020767779372544161923054124995552560679437967373010708298768841816715168774839526715609312627714503525456040233250868338548053106293823452323784220681842283892771379682591179243532788232738855847478200297284937772419182778804373451201313699285607814745083279675712801656436014444591759932329290356677748694485821649406358047699137683594911079485064647737254256679906495243493001659528443174015439620607836213653146769363061180145565649407444329789933973377541541084922461659025462362921445270972890931150256813314425390341325304689819017094067943284712580897974482410527201414712971213515479527174706527078627917105002580644974444565825750995723058320049633633273994214997466037704516764157564707792228105399092792535714025630502051954710927725361822890662947661047872402851991781075744782687682793518565945817308757858525310871774669592082949684948474807886180013445035783360808526587233552945478201279581802503734995416582169377567491375260874100567197285258555310700661843743771773697726556310810377985075836227956453936825613169724827310533585844790773804708173040677583145650629455627941156956030914791764183619023849586062050752735985170099251415490126618747989107597162813419268294800181827536981218116267635632928053667287780316899097735250525005241143153064607941939043610791751527938354434573184933508431456164713994705926070434379086173243253325641014449327954367637686703302289653385518034964650431943907497014536948815142951813523980107637078701295016775885415929489807938974016283922836418416196154552676332922500784680942889509703999049419623952466187141836482585101891776550698462398013010217454466380165046884123730506321024677641185688405423808800266192198956861386636114248370329439593519482038008186039097081523666917644175847567311969230154174493954552687583965693256112154634023493328950145616195267440762987532394213811855332141033125859100689498593626864416008835188768804213524924379673396754947569666100293216289101649878934398604897422348)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3451289524619407524442501288635574934638321700991087449377210528180269,2971186667128732985179490134066,421298182992967728709487601220233669523625720275901547224568703027,3109815400085126236027799709748,15542774161088553840314512695410584016626817103011228575752006720324240349288272242747,3644650234838872595242509936703,10013482288796625217078290592019436980486762694560665176734871857063695298447822811080174569334854,297428516934256602317957192,231605383173950818781991685205500892688960560581510625641204774890060243019856,15542774161088553853817527311589367999713199071039722341048267811900237033972534880340,272037975092747905303881832,1938474340558704874062212580944608443410540,276875449727126210991499375,3451250032510031815497490104658415860479967159462200971192106124322930,421287737797594343249822415502239275781279994486446109274943006855,1897366486650509039845134695756042769960220911257941536560622007300208426357106824,232140323001598463169931402,3451274715078391633588122429196154222846971930081072891656848448694411,32470161148235592411278,3451258266662247029702372175084617386203201926160678486949266195753104,28272882966733286359717926940885269499632742184632907744489976564387424404,2337507670653596717378963679382,15543159546112539721561144222415203705309133459110471731094031430199823251846538209434,3050424504739119251528302045340,421287737797594343250268484851389001262263976653810828931388156062,1897366488086072283270992000181747642273458594106473061186845982620959638730057892,3451189148037892859902545361598832620295100520705297965963889415039141,15543055800924153176002534094012875424057786107823874512450142809907181298202176661670,127330109555257322547670389527878886790106924823536073626663725532178692065582356094003369,231607702214646525357564572480655567583113366093756669849419986497158658664618,71786750255154611560057517348058736811,2228553225847373309856448686252,1897360151951143293211973223393355585326727780730302592536095085019186965492541615,15543159555160563877336662863027781264117547031511260838965730032006976762664740726961,28272640266322180632558432824001098322600031218202054219617654270275627189,217629966953473944232962231,3451189148037892859902545138564140763642948433198416786296556541978809,3451289536470967937671775993240989305580190172241340957719512594262202,3451189148037892859902545138564140763399480225718866211131083113375931,51428123453277025217091041863591477386505407306246662777120960,127329684492681102065696098955756067982273792804369578655978698595255832502973302561843401,1897345678823735687019163262328158748530771347460623500173012294768234982546876625,2287990063768978781201242532152,3451189148037892859902545183192853750138999431761529981883610016196921,276871021986051799087098170,1897311298961005109108584656181733674988823671427322024372222548664160081356794171,3451289524619407524442501823918797239001516774703863593875618586175804,232139881090439204602030397,299847992139194518105270590,1263255766827695813455123735332400299157823,1897360153386814379713900890134616333766006752883218196028122208572346550963317056,33797822252425529305409,231612119871574876776224373414332971056420842895513644042375230650543127144774,28336793219106019387720,28272694248752924356102628462926622259555100245310893865512906053819574601,127329077423473669721057057686084560042666534408596193300106486055144772652360573711034700,295012731618624760841414989,10884026937243897254759699910645407101374081367,231612119831120146230146245206084131543975229039722641809334519326252771584347,231605383173950818781770954948993067965629871324474349217673689332170712426900,166469792717371357906369516456613430739990567943975226178982026580840724539810,231612008904366922669367895842774676982275251532841010083364853400519199435243,3451189148037892859902545138428026487403109061462420388613818630285807,231611346336720922186167060275837228198343574970883795772333261277107114486256,28272626786348847057235541603854199219236797619949624539054623285312760305,3109858921414632362676747086322,8544730459006614336523012912426543403706188222939145493282741823444524128369424139773240779352563,3451287879114850203236459133671840218228541195960318069033906172013044,28272141500726418308357572024307575657372374155037866607361514078456785397,3723869935610359491758892263926,15543226264069607809242386222605009167593492193040778507937849162488710017347384257015,28272626786348847057235537218813906004233100541199304649554177283650234872,8544979006243510638915541957726743695775794829390444236320223134596735048850821114848286721976831]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7084253526560941382069727845825514286035664293059912645176232099718857787460496687618452102199494257182377197442388355070671136180611794893646411077744282941715700320327867248583684943727461958479702329087590349572429495579007014368023267130891339236317722882130502258336072881407271687172097519469322937625836380419577119258241526472936158717206483910528844638854708770505022267995899826287605874177520962308286569034240281913047488792379208452325860555289332834047311512173822572505319849511111680031176626762898442325345418968988095038941930840755959540473365032069207996771048048029593994750994506080755630817043921636556968835556533344566012468420215314541805255847005787287306587970463819484183114490436236147990506987743242913669867659607597554789339026858149668786717098152704846413524017115100211832345454577944850071143954651707149548319059724765899062448229071428419505330378722669154022029470174952703951812280688756717207743272944333979700098902393676601571177980984540313260179434741492361042096542173677418158505023430328483142823015051844136357035402518187522943319782609211616375553021964830481608022689511314099064529312319263316234425930182616119312607881363502668979054072008876377169906305260122809053620984747415263732335273296733110677862055585710994480613723118283258977601552499532737113529626287035675040035545310955656813369054422367622874231890466108509774472169632885976546090593690146447541458338691214514935914160565705080245873790050652449821094108446009243691674887147410868020117132310856041088769971709799523356879483451314760640760515212352847832326652976702011180367224647732282455351253042106176477096887740482692992933426262197363760894306120199460518410955425655096852876517534325088210076595875725475851928063583563444128556698504778108587561946042256761991558623361976554289043208873234572447611613706407798233420327336380667155583318469527413109674149566124899855139003518996494440290987179085165363833234538763755131845995137512869791535029894517995921388223354848000850668356215120499505998444959249822404682796419116812848575868576425953815458570347038168721883511283088923605813677043462102008152142960533778188789764154138970035242831913378990672286259478861850662475491047121713818009733199337260943040500548762408102198162094073852399776206629133998625935419284782228510955061910082254532095385951891924072811002697393586566344109135531221442367039579151571752187541770857175482318409270781371699906489688863002695230766731545589200867487987824106642076600736488648541940851721614330008155838980106702599298589088194853073951044449842589665528912503746962632280493325821831217094544231062611787537265338538133354398739622273402507876101452118814176638008580998204208206432066960629187850194111856659126495411462889688369581601292945606851426409857349741828649565752847114127859538785019513704977953507140291984120677247023176934141757229213903507765366781453548599749711161835273591151390469968705149670274601754516666081309970634888010079159864764312223456162209678129891324636593455997595937976586176864789964449792603133143208474348600004572299829018674359905)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8544917886708389704038333942843176970945446516695470737776957379587339963481394396228192006056604,3451289524619407524442501823918797239001516774703863593875618586176158,17850659869129711178021373298780831,3451222058932557354994772934899073467430813003663182051677986089839264,309522350535418326652201634,231612119831108623479934544881916699337194068218986015434322475944852501834415,1897311298961005107460267662939155864633430643232151394024893526121240082810514097,231609469061711303741894119855541789722620066957220189137682972596882835253960,1897344772983115483877910083972964000275049496146446289776519892616016231950199497,24989077542822864854470062235626186,28272586385921759225055761614707650495191503706180065649724069755227482830,15543174342167902572946067728341107857656771601054822434050288652728809740650549619407,22068054008985422447789486073195216,421287737797594343249822404593264627477734986486078950350525836063,1043057917359205851626344349661443286585228054558001158847990377248091090696635483586750982944,15543226264069497381307419591813695035668315637363768692214225379766361736413197904673,3451289524619407524442867288596452948994873710193547829476395792476962,28272141500726418308357572024084404850574868165686165793332260477531859751,3451189148037892859902545138428025822789111169004483936710288490113943,430395450176852902573910938,304677642975817687855704987,84415795537790888402028072233670945697,15543226265878859203570511044115890308355829918286506200574992064594994326481524763583,28272411106775509852117179882693209847187711443995567144507688912541232065,70000467913209527521525433653509511462790508515016014978035842736359382247308006709718629347993889791]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 696935545442756916638724344250172636731082059642657462292840330972262690353955728769259016929546389494011402602114188854888428708483410131236297496393592874276062519959406627073119192241884605999605975940825497409437685714972711724321920945167791186438135352987559790567128877566960634373285596390476971565410296470647293894073650742227463454722286165354715567614815908590764158080509131705244248311568252670257368860112986217626389500706833585479081958128395686129659287883895872390898466312039699101137012583091646064258441434574122625826240360942632722900519027999486707966435996450887324436380413538220449808133144269335743873676049188154128618272914344033153807994399237796691739468070257427363886065028284419949925250794652077642014094200474279742921982665645703067877865167566869684521236321416599106075201128401684427749963614112855404208378045657748884303623802420031677135825805279959015845766831682889091363601281202564748121014229509552043109302170544320670382291445715782027471532162072984026268748476811552653299882247669066701800796953266065634439921526042792480649514409633436054796245915115809311055713084264316576789866310517007529554311864807436569835032345554005267746423850570575803035111886812927598379851620418522279015414055522584573754914029322676318367334973784189895353500189364905922201461659497911832407843643573327236079704111305550467749726906765997464311347503189260425230714630642452100282800927350682227841006284301889114273626907399567645764988239068690589590134417449635317070909340920601196155471088942406402453833497497249148156510633380711804590664736346095864944485902531251038077881472477938622956805276821633805388301542541291851539210739925493086971479967860199854164854778645130427246295144073126453352516704130885479836151074583370649851716663275433970072718992679641518358062770524216104641690657703548587124147273375288033727063911110888877831791373832313942202528666851567247942997124980894237838514672445653307960405318018769268464158918383695545812815401652445561908840369603401688678110733708506426578173089293501607300592053967964124920991287148742345906448816236024078823935235399337975846377462462045207999004586433564824280183411678267017916410819876206106571144785948875988304097337824283952361121833105611834314517719097363746505283389598004662198002966462442349541309628206233333879943008108253886367267586386270147155035991039902007455130847497886482739262845048511890285917761130777839932310816872901670357225431521820749670992633921526403642522429931154477367892340648170217970604278429278268666915804428237985624253360817035119290519655632735900823424885266990066928034033692731332453853962877441403201331853542347801598345995325325171692139052795830481354416039150915611145352189106075901756504470245896800222964922930882720164401450115301463350941002596327879711474295662068416575734467762627948)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421294969116879210728936451953856736454947799875138926995708325009,295011698492808666714123469,10304662541234239306888192411348182,231611125858314925636571275201071498799047931316557346931534468531615629061413,3451291170124038411421912463518768886328931717084582596522293576609062,421287737797594343250045477399404587456871180144582998995384937769,231608916922003560496791158001243061020667718259000365893319439355371917978922,28272559386482179180636050551276324586049791146455042762821752316715347243,28272478506642177728716666550231063527157770235021775141104309005884599596,231605383173950818782040710092646705367769066604228788264195519523192103284013,421287737797594343249822404593264870945936421259729868715378093360,51426725805370403228738086498201248471402458704730797661695291,421287737797594343249822404593264627477734986486078956947595603260,824308096102599273013529784113173000720224217184088984352881017410266744097453689266984813933365146725717,3451189148037892859906565070986204636236262612818933763164471305711057,231605383173950818982981561335423807303893514576488467838699627135830439767509,183777977410481719419088342,258751221531129100567849741278561046480851538076917178416048928962689266036185,270821817014423909278985690,231609358633769755092873520896524633045719545980755056010052070263978608831965,1897331201168081502261945577263338641833479072947493607786390490280270554482355698,1897331201168081502262146640696261005671299161339650268649994848367411540176154111]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 41209952077973164808278698161546021269159511142029267485935569666576531134812217924860581013891180518696007080165742240332873647217520161714573689006805540129817393974118915637332004021845889927224149642357207057148887584601088335186946827387362037311257549960159345130062626318030734080794077688474077262346352717223538216640663371774868527226800549349459351983061279885674459236887223501797615462564817547731204707481803241887287812373107569272778493071243975590590648188175089028603807483708188371527086334558325927228942622473064819104352794305738785798808298925828846918202005576840109763750694440688899204485129914545448717959901242810660844073881323370110920457777146527221303928328585350538298461331835113152762975555616057547838353193164227202007748333672784915341199050338791381635855062784291241725006681273203196418578379769081679100741554040032368630337276671622657174918549285845092746403228427293151987572096151444105966170313979304932860634421268373680425942567261465158396098918951185426738912374806159887948673779168531567796826933878201797287814943655754594624098541209888465563476722078519807130609870537321056994646478557895246746701032432190883460262005714716661372282902842856956158960743340911753564781942812448991433706484311793754880361617283526542607179954067708751038625916301381591013349079948605484088289359073234700952406805075198490907245614627836728719814422454402297916767496774850877880644821286827974853500294208081478050999936710280630533859854745835647895321264618024969174735351253039399583138500147396414046416992910287528597021568271489398520289148992974477240002947239618198244626147045374709249545719575943862711002343387955532152858210578558009582639072657255443675005739717239080888576419105182032464568207021269083872614772481889534411532932102751578056603711235085772103884226438168994017399180775901543113626225070875281945883196314846641505148217379341256871437006994061129784209257914822325817138082655827750992742043171676877680343220202908844753835641023251125164079867223204796455381219286572114304408771266960542832032001006070305729990911167651058019516009340617940218309208597990523096412446246961015105621719841643281602279062454417821084508049932971928758980870191850268366030113244782574161487800838276678481593823529006913112983110115810012480613975713497552337268417902703954967805127980134248296303101118182748458055422289886644901838567136329016122741436998744967303468998828148746172433596279888249638676672467423345969228663083763810936690842115439281224916977411040139676763444339010076367526896771359670071663377723762254091252832599993514820315393264688535631256442416555696349378541962664365736832782663282460414065258254142698776396523286863076321335988373266435157084046185053338784789419007637517712510028516684458080659789664618671900966078152304805218510732659542760785549184011187656228752787333474988065224)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [231611346673723546534664697122988483886632226326801266496619091130964134604409,2179035628555872946535811690106,10304662541236600490123030164844156,340173277391802455992977106842455168933882593522173868279780999946089697947261,22828256794951277588411137672839286308913047632102644698942523073608787325190993489534,33797732151842458152577,231609469506571816514451035874191695012611251380480581615777219118560766602890,231609579934498554818937676002426544132238698523792113642110193504778030690045,51426725805370403228738086498201248471403196592538932221325193,421287737797594343249822404593264627477773677277412986715439902604,42186924860731963761661130375375613037715679927342833721911851518814072717,51426725805370403228738086498201248471402901444633752868499342,628634167622506078506426965823406094151876508590986529601035186064,516739857724664067639889061409506259813050464267648807889124568977,344690662761949714358781331714696603112483745000722530985578640191769088896914,345595288459116247135527980035077022004967514822179273746659699446916452724627,34677824835423830360932115997218203896942669338687262182578169622486593428,231605383173950818781770954948627424882010576566424730715929385512846689677205,3486193907448908450642180616087,3451189148037892859902545138433472334826437701643087618753941059416056,23192507212243601789208536780368699099256372276619614607085149893943733746312194306044,206902009120632331690479329741772291584523710817204932498303001384964657651112316501241855]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 157201306357727751768234532927380651113528563600854487518707969971536481547435157140908139077648373220515998214548894205397167811578811849770366406968369188191147015839648801534726495552968485079553288537505649914459243037350456469478345537680251600603866363866600893550865135492815726348227118983825632581109791154065264159815883154515736928981692362201902593384143376170146025555528615232019640307402671995651688473335674571492791370311978971770301747771713361279297012893040919032723877713949862705658687409378675755683357928143207825244982861733325662710551894317818953478058158829268767032471600148253583013977284085449052285293154672610648978641740918060581281009524274761588840180905650163866620849215198220096277418885179538181355820099517129933138441575655004384702003226117187506021570796233757913636452080867525324151364894574377216851949054510011993435594224232803996470476285149627001999178584365357394398953287731294986669378294082824041146898378177454114955110866413413597168748660982102661227934753408679695818355805462193473826025054077007234194546755818810053528383001399253090157382865039577731786382781286537495822027535977913044695804493344384836702602401497672089523140529824615239637379919630669174667512244325290134310166357489754315919545155270075803427981929614271700105964882208133123058136566070802596927531639095310127668296177579860125797561565539854169093348719189079198147988785674976395650670314000577134789818468775657665257011337817905987364138317715598471256460261018318329554633293919913662159612986894643369142518620537905483169951852847689502417566228152179247874695193649351450399327187130122215517581718230886197334245520380087410205860137581742598388891138451979644306921080777546050448802813591777357137378878589203708078818323443021947180615252176987281676470847424151656844471427270545238326726530730974316188287258232089959587283052810608191916072539730275268643212078760664258207790881623309850856567907845226254213105190136933392147549478663590383405907989951019106177190051471227051549833922414232676840137764773870372140911966179942815208117517447157591120503104558852575109649799562751058675999736305445674108659782836232023281525201321703450280171814979658702307563715349930513724269545617978459593859644056270513852304547825945443952600294829403371979361249506952545352011791081051168848463325419715433033741022762165685261521692031628048330984878001138630860401648317667298715105629367001151806944578213384995317991002945508696456540699230685948875471810026076433316818456023641260161319551242502168805058076278885222278049896397467645873599443993051931410923802080880378736466301401363401869811082418464909993194764559578433670654880216062284825840361650766032374637811986094370057697978564367871751623131061127310579418980154097400508553769430396515145173271510746274319398622141571271161229704682346286801191704910180649972885433714615794163645738371388356713050892012529594900021416)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277676489913379300383067199487457088794245447354833711351]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 248 s16 12288 (Replay.Compact.unpack 248 12288 83307815431867932703182601671586887848597953984790465337540675131963058739419367188612675458910478250174759830228958661483519060510194803052572373992035510890978794932149566813264956297446759680478931825204141051605695103970284366762119094275345940520708148267155308091495222688286996316437719481375438103326699773123572925566861154132366507863544746718363732087966728032709560787350103039357224079799576391492001303789136565785444123088028882037786590969651377382621750612397807072799342999895351222217779297828718897763608771735260242831833082054267482836108835436152178068771701429784637297018164308910159543949179356360917554134808079414184510804808229192331431678219925942585800690076587390760831179313014649701840474961392685809450661874312017030666287819477846587564648476739199459623753887699880470183217352174892897603394374576627209363902137028344415932504558017196574829423289901176743338777281113602488120842132108848778102917538832926309088310853067602127658286482847457595964817134538916422739005951342610152466528940225993861448772692647731110470202911972808896175539533763660350618786564158532443953996215695814790341147693947700708404910091001728550624644030494235893002338092966470619055534197723014948112577163133620075981335034920209710710468112844658267065380328833762968625337695315329255285077774892635630412625938303737214400729547813057116662)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350746029950126180908778922861382955747808723117736460288 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12535
  rw [show get s17 12535 = 115792089237316195430350746029950126180908778922861382955747808723117736460288 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have bit13 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430350746029950126180908778922861382955747808723117736460288 : Nat).testBit i → i=40 ∨ i=45 ∨ i=59 ∨ i=60 ∨ i=113 ∨ i=121 ∨ i=127 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350746029950126180908778922861382955747808723117736460288 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350746029950126180908778922861382955747808723117736460288 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350746029950126180908778922861382955747808723117736460288 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=59 ∨ i.val=60 ∨ i.val=113 ∨ i.val=121 ∨ i.val=127 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
