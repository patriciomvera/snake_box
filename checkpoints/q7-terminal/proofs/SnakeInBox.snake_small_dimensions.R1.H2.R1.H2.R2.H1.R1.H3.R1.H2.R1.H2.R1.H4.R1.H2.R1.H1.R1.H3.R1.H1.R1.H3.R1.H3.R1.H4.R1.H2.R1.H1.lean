import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81922811273347) (leaf 90718904295555))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 84122371432581) (leaf 110511187435657)))) (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740152582149) (leaf 24740957888517)) (.fork (leaf 42334217674757) (leaf 81000833945388945089052676)))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 95118293049477) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600842271574514024582) (leaf 44531361898505)))) (.fork (.fork (.fork (leaf 44532435656717) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 98416291111043) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46730922074131))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 83418980840616371454885892) (leaf 86321931657363))))) (.fork (.fork (.fork (leaf 117108525670547) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (.fork (leaf 117108525670533) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (leaf 17044108140563)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 84023517546404981246148614)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346057)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (.fork (leaf 87421711769747) (leaf 120407194837147)) (.fork (leaf 120407194820755) (leaf 1286173))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 88521223397525) (leaf 86322065875085))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121506840682637) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414157133615890572)))) (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 17044242358287) (leaf 52228882915351))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 35736342749213)))) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53330676293661) (leaf 35736342700049))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 91820295217283) (.fork (leaf 98417364983939) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523)))) (.fork (.fork (.fork (leaf 55528088969251) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221))) (.fork (.fork (leaf 125905692565667) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (leaf 8412526037914533249156))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 30239724216359))) (.fork (.fork (leaf 56628003282983) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (leaf 127005875298467)))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 129204227498147)) (.fork (leaf 129204361715875) (leaf 8633913991695749628042))) (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))) (.fork (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384971431))) (.fork (.fork (leaf 131403384971407) (leaf 131403384938639)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 26941189333009) (leaf 62125695688745))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446959) (.fork (leaf 62125695688721) (leaf 35737416605737))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945)))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 132503030849681)) (.fork (leaf 132503030833297) (leaf 8855301943827497287824))))) (.fork (.fork (.fork (leaf 8855301943827363070096) (.fork (leaf 1466419) (leaf 63225878470707))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855654)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297241) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 68723570860077) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216607263) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551768223) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))) (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 5839069255))) (.fork (.fork (leaf 6912811079) (leaf 6912925767)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (.fork (leaf 15503794375) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 57729259987013)) (.fork (leaf 40136939708425) (leaf 48933703852103))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 48933166964745))) (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 7181279307) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 114912724082885) (leaf 121510062301387)))) (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 44535523139655) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 1712209))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 63227757764691) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 51133264076883)) (.fork (leaf 51132995624981) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 119311307530437))) (.fork (.fork (leaf 121510599237829) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 52232775721031) (leaf 65426915254343))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232641470535) (.fork (leaf 65427317907527) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222)))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 48934106603545) (leaf 53332287348761))) (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 53332287234073))))) (.fork (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 1794139))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 53332555817045) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053717709))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (leaf 53332689952801))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555800657) (.fork (leaf 53332555735073) (leaf 53332287299617))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 1859683) (leaf 63228831637603))))) (.fork (.fork (.fork (leaf 63229100073059) (.fork (leaf 63229100089443) (leaf 63229100056611))) (.fork (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 59930430971941) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 57731273252903) (leaf 56631493189671)) (.fork (leaf 65428391780423) (leaf 61029808136231))) (.fork (.fork (leaf 65427854647335) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 57731273498665) (leaf 62129454243881)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 8855486620552901755048) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930667) (.fork (leaf 62129722712109) (leaf 68726792478821))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (leaf 62129856929895)))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913457) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107217)))) (.fork (.fork (.fork (leaf 132507192074449) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979)))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 113039213253971785714155574)) (.fork (leaf 140204444672243) (leaf 136905775538407))))) (.fork (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 2039929) (leaf 136905775325369)) (.fork (leaf 136905641238745) (leaf 136905641238713))) (.fork (.fork (leaf 136905641107641) (leaf 136904835801273)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 68727329366109)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841393))))) (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3547567) (leaf 3211529)))) (.fork (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3326221) (leaf 3211535))) (.fork (.fork (leaf 3293455) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3358995))))) (.fork (.fork (.fork (leaf 3326229) (.fork (leaf 3227927) (leaf 3326231))) (.fork (.fork (leaf 3424537) (leaf 3277083)) (.fork (leaf 3326235) (leaf 3391773)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3162407)) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3326247) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3244331))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3359031)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3473723) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))))) (.fork (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3424585) (leaf 3539273))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3178833))) (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3227987) (leaf 3277139)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3359063)) (.fork (leaf 3424599) (leaf 3227993))) (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3228003) (leaf 3391845)) (.fork (leaf 3424615) (leaf 3539303)))) (.fork (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3457387) (leaf 3539307))) (.fork (.fork (leaf 3178861) (leaf 3309933)) (.fork (leaf 3211631) (leaf 3244399))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3408241) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3424627)) (.fork (leaf 3539315) (leaf 3228023)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 1138823)) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 17046757502)) (.fork (leaf 12080021515) (leaf 12080734260))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 123154966773776)) (.fork (leaf 98966247473176) (leaf 138548666662936)))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 139648580960286) (leaf 98967589650476))) (.fork (.fork (leaf 138550008840236) (leaf 98967723868206)) (.fork (leaf 131953073193006) (leaf 139649654702126))))) (.fork (.fork (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 17046683727)) (.fork (leaf 131956428636256) (leaf 138553498501216))) (.fork (.fork (leaf 139653010145376) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [6, 3, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 13 1 [15, 5, 45] (by decide)),⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.upC 22 0 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 0 [40, 46, 34] (by decide)),⟨(m.upC 42 0 [46, 34, 58] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)),⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 0 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [58, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 4 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 5 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 18 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 20 4 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 2 (by decide)),(m.bitC 35 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 40 2 (by decide)),(m.bitC 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),(m.bitC 43 2 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 48 2 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 50 2 (by decide)),(m.bitC 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 52 0 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩,⟨⟨(m.bitC 53 0 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),(m.bitC 58 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,9395867650,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,81366276542479,151735020720144,46182978195473,81367350284306,151736094461971,81369497767956,151738241945621,151742536912918,327691245096983,362875617185816,362878838411290,433247582588955,433251877556252,59379265671199,59379802542112,332092513292321,393665164447779,85771840229412,94567933251621,94568470122534,217714846175271,367281180872744,393669459939369,376077810765866,499224186818603,23356280876,27651248173,27651706926,57720213552,62015180849,62015639602,57718050867,62013018164,230917039886390,160547220000823,195734815412280,230919187501113,178140479787066,195732665831483,230917037920316,459649822396477,477242008440894,477244156055615,512428528144448,459649820430401,512430675628098,512426378563651,28725121092,28725579845,398961164933269543421546567,58794086472,63089053769,55033827402,63089512523,63086891084,34536232497912903700558,178141555494991,204530908565584,239715280654417,178141553659986,204529834561619,169343313154132,239718501879893,204529832726614,239714204815447,459650896138328,486040249208921,459650894303322,486039175204955,521223547293788,450852653797469,521227842523230,521223545458783,21745864801,25503961187,29798928485,21206896743,408630210234900743977504872,32174977212080062009449,195736426352746,208931102888043,261707661021292,208930565886061,261709271634030,490440443531375,477245765030000,490439904563313,208932176760946,204533591281779,208931637792884,490441517404277,490440978436214,427975384820241810414702711,244119770468472,230925091967097,226525971714170,261713567125627,244119231500412,261711417544829,525629111111806,512434432610431,508035312357504,525628572143745,244120844341378,239722258862211,244120305373316,552018464051333,521231599505542,525629646016647,31947657352,33021399177,31410196618,31408623755,33021464716,31947067533,31946543246,31945494671,33020809360,33019236497,26577834130,26576785555,22281818260,3664450022650534889795930886293,66311590038,67385331863,65774129304,65773605017,65772556442,67385397403,66311000220,66310475933,67384742047,67384217760,67383169185,60941766818,60940718243,56645750948,302267762492004626020765861,274909317206182,274909316681895,556419732115624,547622564827305,547622564303018,556418657849515,556418657325228,538822176313517,279307900653742,279307900129455,560817778692272,547623101763761,547623101239474,547623100190899,560817241297076,560817240772789,560817239724214,543220758712503,543216463745208,279309511921849,274910928015546,274910926442683,279308974526652,279308974002365,279308972953790,270508584964287,270504289996992,560818852565185,556420268658882,556420268134595,560818315169988,560818314645701,379611858025047785011482823,25962752060549764190503218990452937,25962752021863400147132925538177226,309522645737434884140306636,251482546378130106297258190,311907879299243541086212304,23909610725211147210961,2416152787,4026765525,6174249174,10469216471,36780085465,38390698203,40538181853,44833149151,3490025697,4026896611,7248122085,11543089383,37853958377,38390829291,41612054765,45907022063,129757137703152,129756063437041,129756062912754,402469311058163,402469310533876,391704363136410020340699381,391706724319651455163306230,31289353326164871090423,33650536567599693697272,394124871286943072905269497,33945864629959086248186,191337842970875,186939257491708,472847183614205,481643276636414,468448598135039,481642737668352,226526510551297,235322603573506,235323140444419,235322064605444,508035851194629,516831944216838,503637265715463,516832481087752,516831405248777,25962752060549764190503219527389451,25962752060549764262585005237047565,2337514919485463383937099796752,110874169617,86178107666,379619974628471217820340504,379620269776376397173166362,93181881081063554290827707446968378520659747344669,3179184782133857213496648732960,104431063329,110876397861,114094936358,29856974723800339790458176694391079,461828554846805744978694441,461828554846755158853521707,473913975381508598435877164,2060145022143449308805405741357,116243075377,301056917940763964056211763,291385511383846930658562358,20771653705709708026163038458679609,461828554846805749273661755,110874038588,297423793991242605182685502,28042366043830084112704,229723062631056051436032321,102284431682,3773395991840173693419877044547,696981374102783336584288512231770890441028,696979375635865440794415236090395668844871,478750269027835068952154440,484784271504135513069195594,102285480268,2535609513438380717716632736079,37783417958417406103889,8600633083084024076584563507335510,308303240906006947791933783,2466236504464184582819367489881,170161387127468202615645079795671437661,24501764877506079494713451443851614,470287788290532664729211232,20771653705709708188292620749050212,8600633083084023788327799076557158,470277161668759962972721511,67797605706495997883648211980384342379,309522645683378482124132716,301055294375075096216506735,1992894264339822927009259099388007521128820,2416744297419774144189433155957,309522645683402684265075062,24015492190628864552925920927945079,105505788283,309521760077484981921517949,170161387157184808187556202357419348355,111948763524,301056475002715806500065670,309522645611327497235796361,309522645665370692764242314,309522645665357482517565835,2535609513290716715134036709776,25475914766627096899847914416869777,37783526058004213338515,102286004629,111950074262,309522645737421677652578711,3525801946881099906468214346136,4169529558678970041954773569946,295012731672674566863458715,2535609513438380746302056534428,1881880445346907620353327534493,309522645665377284733538719,2079960525695456527984223687072,2535609513290608606741472973221,297430878405763610013012390,2466237713242430244858865783207,2535592586705838537843216519592,2535609513438380695724521132458,3169281252668854067275066937771,2466273982050450724810612576685,308303240906033336071000494,114094805423,2535609513438380711117683921328,309522645683349892941975985,309521760131528172617109939,696981374102783336584288512231770889916853,37192671561568915329463,302266581756288516842918328,309522645611314291016176057,30830530399284500837764638853992890,86177976763,301058836456188620449812925,3773395991840173693417729036734,70456386216624323759461067773664432578,309521760131547963826409923,111946928580,115170382277,461828554846790351815905735,139588571568818932842967289077641563514381640798665,30992789678531565876414272769593803,30830530399284500837729454481379788,30830520495764186554687255288385997,116242420174,479948568225676996370371024,70452816175774495827795735522111001043,479958604479581744309408213,70457359891139638563532955323616924120,110873776601,696982703006230821012279327862065770959322,23204007592447390939370032240038363,25475914766627096899847914417197532,308312981777792938081489373,3783299521304960605267365433823,114097164768,2436488466673677722497690833377,195868859424670205243167202,25151356598887265412911171535933925,116242878950,30830530399284500837764638585557479,28558900509164714169729300489081320,3763492480676610742045980365289,22068380834827200363113491885986282,2436495720376259463445486866923,25962752021863695313052498836361708,2535607095586705459660727423469,2931643918988356115240303333870,102821302767,696979375635865440794415236090395400507889,3783299521305122770042350047730,2080014525801965732134944946546010033033715,2416735833167861145130045182452,3763492480381408725488492253685,3109780340941191465814249509366,3763492480381300654491941310968,111947452921,3179160593728676871368181158395,113021063676,86177518077,3763492480381408776077034000894,3109852885197285618142229107199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 65738644257085097019850989184066916839969919088696731148263112230123936964624331192320240089992970103512001876550253709912520327786731287360274429103495463987545138980667323416558401794000015673292097868167500102335724478555532860937974386428504666476193466061543237643303673534714062591440759701124839115750633960334739027182591299312052847342235278038999965897233932491008375759973552121466317491055609726662794637938513713498845416592122680645333238160327890843188151212836865267630804717828524361168152219725370001894471546678624499121054255252143624656573807444743534199851395468824760903190955385219439516355577055226733579975858237653225751340650387955551758092442844790342314102879054963285542388593232974715180757510514348530534045080194653440677030495665756303058131562465541929255719938532369979132860207873073475849638663374175010154683115834324958065422620873648318816897852477231846500502330671678880060203021195529385209762795407003628098810738830745428645875555203101514979155255910500679494245028992703132449184110886000698977736540083321639955840785793011261584866878024526044631620760446864229647986527499150486151112108420367480865499939770776096053905384718560483626905646755370123701806339237567819198303967905566989456137216649891863950315295979671162761862816445405498619993291709296337775475014207503188796412859015827995086774028073828682130918882683141403812973177425064085404782556870080257735081818929956784973284768827643480622746743928359112641309931001787265030446428531842326057252307189471103689848209585921977746840089388097374082514462185912246117825810107101794202863364542706854482432515453422885089439431558846486770216820603142140913104112877533598660311410677744100091401667629046482612308919515336014036112943025548914052158739572097497750965826091712637353295081517733145608027156173486053416061801013543075096068101208425392575349306677493948649491487493287961715029455640287222863810527110810922887992716323956311989872119294062601137810464386942599186729914291999925280723161274506791243685252049880441923212486949043933090341147978077648391652227889318225830516200004587984766249966902119516197856395653555076697614558225646520840873343471884672292532907485441373174353695702069049904507666932355973229191301231592297234271037739708304015081660753705529570216472447967356144405419758168404570970693561499727136978774642109788995819246267503153704297495501043156022879019490876717995213758533499641160612389539763127172009081264499365751240625429567079936875167613151742142775921633292563161890822743350381064945186757863445974568185330816258182673262632750069232672083418719789658278511497158751276353136369446209777270989384856624517773300689578629087502160469634922600624342973909606049902570430572761905058136702359860034993001911009518900152623870644434972028655860810669702153258391526773513018881631607824644713927585607339101183648580322840342105270860750630805278162643401897799762866842508715371576101897758506856200040785272063572005319039784930714442333000782237197006703993000661479131842245465633900045489039858146450554635534312511126221304243682661160480627342279488345480946315297877709927567057701599287493021242062902081170315527676327419582815196790716308920539831271003121641567952813392200607266173514271361350888254920804796348210967931187347784796995184694387313136200553913495700078574495892787413111642741591067242647772433599936560296172720732919405972999255975678801288442660172154029670120386121398891595278757156367660187696451877273565412159075159721446825278487569900144428662655001299721604959637525392087557552822896988494464419459703625258626041727436036049570749019128653622590361368388828935088019252700053706060407002562592838377076801831338696505796909112687599067932339152701643063160067371205742013869498884262715297934736672226319644147226425810069729084206166324625916873066313096231919900845233957795546581559391383349109272389652865871538696773837885065972638036976602647226567993515094365859627421079271698716962428976302577036610717385739451267994324989582805129539396544029701536763149498556504144226337141448718873375542287711540962813851577178719181793574030545346820488574211149044642205867051151533903478969081154928699987777672426813246617666469431994512989598987230536832986794151154512885259749199906068656316319098465919474366086387430527724193414539095248209075589864014193207803906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [33650104151658132509185,114094019074,309522350517430315079471619,113020539396,110873252357,25962752060549764298607203038302726,23041411592298500866392150830879239,28558900526089675536221329599468040,109799772681,461828554846790343225610762,696967412583903376551116235834102146798092,2535607095586795566837647446544,163514598081719703039442596497687450132,305893801864919384413311510,34831632655246777520664,111949287962,3070233959382329738058779628059,696981374102783355927101626065837685215773,2198811229143649199982066995743,361484464525216039005655587,70456386216624325530816945786311741988,9317956058027188911068416241286539404453251273538647953960,32470161148251430588970,696973397761173752458366480077895551160877,379620269776376397172642351,3783299521304906568672933286450,26043881735241000870702729293337145,85080896283817780883480220993607143994,304674690433802035743035963,696981374102783361978372380764608531010109,85080896283817780883372101615322370626,696981373615926245292694270235690526577219,23041728536384761322409794609123908,23909772878986988360261,32321614270791040504391,3763492480381300700669818606152,25962752079892577412450068075024969,3773395996563116707419159269962,470287197922664710911758925,3763492480381246595901639004750,459410703171527897864082000,295010370147117757173961297,25962752021863695313052498836492882,24015412928616427339378711030010451,304684728561435151883965012,25962752094399687247816819125555798,2466254643221779512487256396375,2515764992124405357769662272090,2515783127635229228480132158043,278084522940494462989242974,2377115705658155273132728521311,2218658173032152656622277759584,2466258271770738336373847757409,170161387157173928150219480681946944099,2218641246004390513975471247972,1393962083348219515827364025311779136082533,170161387157173929478096823612882948710,2466254643222374047011697201769,3763492480381408751883483222635,2228553225847157128276899795564,3644650234838908650420291539566,34535655966782998516335,33945143970446965805680,29517817271173190390385,29517817253581004345971,309522645737445879256584820,360275537912893099765469813,340930363327552033328271990,442485446296811935570006647,336094070185619924984599161,319167042135229309839872634,324003335781555780356018811,324003336069812544786797180,355439244482743809409618557,423142632912737698656752254,423138205676134613663027839,406215605402765844656951936,406213243949297436000260737,324003336069786156507730562,3763491271455481050856539722371,493256788495342665231176325,4278446517043463291804777190022,493257378863210619048628871,483583611051007752809288328,4278463445251997265129083441801,4278468280955347790035913347722,4278468282136083506145896501899,4090296556919147956344774660751,4090301394983969988251246465681,4209143638755366494641562391187,4129915476241102157048018440853,4169507793586349827613654258327,4169524719433412293938318611097,4169524721794883800937960510107,475112864947218479671546526,475123491568991181428036256,106578023073,106578547362,106579530403,106580185764,479956833592163865285169830,479959195063670864927068840,3931849907134657444862888710826,484794898125908214825685676,108725244589,489630601404366731524510383,109799379632,109799248561,109798920882,109798986419,109799183028,109799903925,282920816586820938068791990,282920816586820935921308343,282920816586820932163211960,282920816586820940216275641,282920816586820934847566523,282920816586820932700082876,34536232493508411921085,2317694585100622549241644585662,30255578934535570723519,34682797512225863111360,4863988760683451075,4863953572553265862,4863988756925354697,26566446318966466548428,276876482852898319552910029,295012731618624756815860432,302264663006639271734514388,3819512132756706006,25962752096817538851023880478266071,2416735833167861145145346495192,253900692949087332160213721,2525695107773648276458404778714,2416739461273719756116578144987,308312981777792936201655004,3763492480381300689674971222749,3486308771930667064002356450015,167502525477800362327216208234809529058,155537688445777277236280410644284052196,478748793378407555699512037,2179039251643550627919248626406,696981374102476294813105850433238800831211,2179001772729533281170834887404,2466254644403037725323146433262,696981374102783355927101626065837685740271,2535592586705838537851002163952,2069153403604909313644324564816465576989425,3763492480676610673863373525746,28883389355890008650011861386040052,24015403004543045831202720606360311,2218658173032206699817806205688,2228558059927122110506181628666,3763492480381300674281539539709,2387020430027524740010880668414,279289906678997778231399168,2218658173474874514391306998529,27009276309303088255751,37783490024808610927371,305890702469599640033039116,3109858921414632362678089487118,4040787420632753455921579234064,309522645611320897482625811,4107742508908417812,295011108088942715088802582,2218658173031540118692564701976,2535609509748491449034037269273,22068380863841420033864592078934810,37045314008291889779484,295012731672674566862410525,2535592584787124932802786136862,32911838036754411623199,2337507670653596706381431477025,309522645467177110828192547,36455018197933184127782,25962752096817538851017280992875304,35126023839124121129771,28189921929233952084781,297428959638095568348844848,25962752021863400093072131648688945,2535592586705766480249178592050,309522645467170511610942261,309522645683378491520422710,3109856503562993133419739550519,1862070986719092325309359887161,1285060426603059688532028858361087620944698,3763492480381156550297638572859,259947093583189105867264829,276876482852898333780480830,309518217906306064357266240,1393965405119936693077053716817643965125443,30992789678531565876414268742538052,3109856503120091105275994411846,2416744296976998205838257689415,309522645467199112336872264,29856964820279730287453196325000010,301058541308287839143498572,28883300220580402643788181124977485,26566230119793120908113,170161387157184803759869182131056546645,461828407020607583086941014,25962752060549764298607203038565207,388084079850297963568534360,696981372966780223431342817348940668375900,3423140386208715616,2466267943767591063765951058787,309521759573011450078991204,261155133526676654541411174,222466703393909317098967912,74445774203715787254945616538280203113,493260478438632557954405227,5709671416650001251754816520731342320740635501,2535609513438380730910772794222,3763492480676610709049088316271,309520579431856254428025713,2377133843235320680886958691186,290175846811524091260212084,85080895838114635599865756829499790198,3763491271455481086042254513017,3109856504005751019983640269690,37634781048553328579451,309521760167618555438470012,36749337333015270101885,291376655703572692219433856,2515764992124333300174819038081,1782829525430318214067821089667,217632326569434120623264644,3763492480381156539303864472453,2535609513438380704522493203334,2387032521352044518912463147911,2416735833167915194939288621961,2535609513438380717724418380682,24015403015424706445376282373133195,2535609512847994848568916415372,309521760131563356989199246,36306507388855183971216,309521760131563365848552337,25962128096456822802563099775243154,28558890586300848794977315641627539,2535592584787124941598610723733,9087618902005669670419954672145303,2466271568626570575564973413272,302264220284781517201019801,25962742176372263129407868882031516,2228552017807249618943145874333,37488107906035924112293,25680714304861597832103,615300976753017211059428764651775691264937,2228552016921805903403476587435,85080490189924980418096507144166085548,282921259470808294220239790,1272149491666300458289085926913464087531104615779210163,2337443590648406740186889229236,11374665109683054191172296955125210793171882936,1252388663023489107927883102951678899000250,17688044003908358672250771307369404,74445774203715786664649797383481398206,24014927624686742370886763183379392,33797732162838648165317,16414045439516299805913073099222574590314288074,357850307612056555664675788,2505882025615091100518956274638,19797969284462789789188843412526031,25962752021863400147132925269545936,24015373314535170207209913720804306,25962128094038823589387852846207955,247858867972308196580266965,309522350535486509255922646,478752777568851908727477208,3169263123504034417097611056092,1355847134777367443422545699052130894746589,90989450219101622767189129189264176721236466471904,3644650234838800546445638767586,2535602256193681843239114413028,2317695794469416223235355841509,2535573241531037015198573433830,19797899940475415060339222150616043,37340732067863076672492,253908023169185270478725872963636597742,22717170368644487329768272528839664,2931567749578026543114636858354,22717170333583424771511195684869108,33507352825232333363208535753200629,2386996253282290156061313078263,35422018535405181604857,30698553024673011176443,304682366351142062699189245,2307798318193863386223118783486,217633066240843650420052991]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 231639290231669177384356148916065905296055644347064896903286300175088742598421715752310414321363999793460975387016389916641979137071384768547631984469668223790467868396236018030666511474702235000444505414945344409592297040211144266244522185522055721750639807726908447474942465359805492982151602061509505297281424519614749257116549918692937384261276103285856690353836104791206747613895558652944620234353690215136009742984459356270220079141871331981186703858877332109886558376781734343423838077730117902728290370811004697563234306010107885514100965859680558353442719459198018963181090643485162544555961178854660990111788595053030051431447239550641347046707865105124511746013457730156212001055521554856253084447872207776534482775645662706498724307667918226608987222300365705186941218477577902893025349285409787604955021123444910213542605008234515741513514623306626681442216261819055078811798079606196119861326820104602839600962580457656965772070572914296557409442170330019886174609739941564416067398822491544838272568114076911463174926641039670981828416896701421387229502276639923311362007075943645126769457469270418814192441182864959465426985759997115227870328196183708079654335758083260514862734815618683262883364135250938675040400687154976916332312866602508552279011364366588311233796517216921483076081270265949481606483383351235655880022475171752629075788061992005988308058554172819740526765142835737977736672726134288091681316871372753834383396144357260157578872830573301951906714547188135015021918711659805799538660125630785376659879388129585089771513511728427345233050520921379183526349233641354920030260001964419514554144363683830582154531317178006588901679571144229297283462413977456794765693704888100967918771956764726486658059183065852105126321956426415688057258311169795245541143176053499498368290873703115246253453269482973671444910119864095640506976155638603447933461788027761512418867953685778199387058343140310790647939603625714651230973083734311908869081978661339959988688100293136373743226432524147632189298068249447911489107889141036226442141424909113329321506550232370555605141734312474159559629250567428574867612826559567002977407913544423683924572839620037721154621561141619347921251743212552944876724274341069921564714132314795063783906939666775145451596319488698601596348811234325981787625967937405723304008746304865845349522474477198871854063251081586785454367005880332961816130883600713757032214996187168458207341427173896180465730464193158880386679169299532376913130845850371285423829707393149378413325130674258639868871064271692946031896476745959971324124409487342651309173699062859165361137329894772038209454364094901392804547736738883689791957112076669256556504604978507659223895354524754130533605793071792872998666023344918495685740112221620356618497891668415681730250208005774577652289171528467595882189896796515267306303917712568439579331459552360823373249020116111298752241791729940244993608852155656944297972628392780893114426685601312837833434248137530303406183063604029641893519731445265613213950881816093704495164394285276646516021709503586022226686642057266507861649707251607999753710189547092359683412220100125299533487967212562956763386425806325414434030223313592382177506661563210052215690283956575234861263878359034582342557022323903674007110444913552289723110711590069035185106281831533880623339281886858962865910180811885918079463426241946227466592921573916764709389475564859135788022016923071498557459821624550203099340778231867325980792055089877439840426965083715958782152383009897073484332942374022054428702104635745637483089557577334215424058703315177634877950072960753874220167373370369832776850448518643125657085198250919038699758973389064798254717337255819199421638287585718997046569128406199424335652770431272845074067920381308140003956350203969725889201377261764942317385443688202352618684593647930633480881898651306017073323739864222152985192838778684074145268644489180005111422684016149744781469697613434231015639107327739406366177446761684825536382611813316412302329302558238127508391839583523072044635854900440686788639272085104122486087491038651864190898)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37783417916627104863236,1782829524102062568768185963525,19960278086147424687357187027768326,459410703171512495842432007,276876482798848542256010248,309522645521233511772427273,459410555597559907776631818,243019918301084286475342864,3525804362961725590651708675089,3525793483957514632296224035858,1109328479248702872074074788883,2268167311384726566704895464468,165508034338067274143522561617041167381,1267792054142494204109090362392,4090256657200985375872209490971,10304553583165017528449757380318236,10304553583165017636569135665091613,8600633083084024112648552952435742,9087618921352024811390322480583711,85080734143368688331677951454622815265,252582202588480234453816423091140695074,83085512698250258351621328679371314211,696981374102783355927101626057038639698980,128617809089700860333219428829049656055407378109481,1137445807864647083870656279453923267145172274601890858,2416744297419774144188359545909,29856974723800044516414816594990134,309522350283243140362933303,2535607095586705494857716995128,308312981777799533271422032,3179184782133857213492353766485,691534862065506381993547226121776928298071,37488324114002409985118,37191734672094975071327,461847149182795861154796641,24340129601038615233457584094712931,2535592584787124932802786137188,766338759660112508049402150582822360282437726106162278,272038565226472660842091623,29517817299764519408744,149552998032478150780895820826662409321,170161711725256063758011176283042092138,309521759915322405422929003,430393531643407235837727853,2476177510334213606610425713777,17201266186720526109506817352963186,274453169950472785764127860,3070233967941727076852239111285,307102431599752552551945336,2525695107773648283055474545786,2505855422014891020492617421947,1842265156787323341012868404348,2535609513438380704520614155389,11374665109683054191172297397883097359220085887,10142324031407546594694035724637314,3763488852275622205095306237062,2535573241530982873046192788615,3763488851832612035582506210441,309522645611292308568741002,3763492480381246611295070229643,3763488851832612105955277444236,217632032502421442363266189,309522645737445878182712463,165508034357877941549547489902951273616,17201464286141474253042658635289745,25962752096817538851017276697384082,2386996251363792715008245798035,309522645737434879845340308,25680461966938727552153,3179155757435102593695609918619,37486918810581583500446,270825949751560991858005152,35420883269812655264930,213360566219486918220386843991190541478,20203696714369596246749858442810537,696967412583903371714232239643079863735469,2505873560772485958945325323438,308312981777786339131888815,291385954105731089848112306,2832519253416520878227651761338,2971186667866800910915966473405,2535592584787088904016773518526,2535573241236033247197529085119,170161387157173929478655269966676890817,84416120086088964778120943507185505475,25962128096456822802563097896195268,85080734143406172115689785660422919367,85080896432393562271902303833058972874,494463942418609938515956939,10385851605610567035968202602878157,1393966071762502398335646880902301729035476,170161873994436420517592073447528207574,3842681952546502449131768648919,11106805688902656659957654529674780390559716571,20771713132875189750676890151982300,30830500685095895032000235791357149,309521760167611957567558879,309522645521213707139388640,302264220266753909519619297,309522350535468915193943266,309522350427345129734837476,1339506268869336162189759539776900436727013,309522349724715414117586163,1393962083753946954199307821608169956316406,2525699946428766116524559078648,291384329783294536016401659,305892768649057676350330109,461828554846766162560095492,10304583293725960377582953639679239,1747775317402283200554601264791981019763980,2693850619857224027070871639310,1393962083753917244847881826496899146454287,309521759915375181712626961,25962752060549764298607201159255314,2505855422015125207673240851731,217627899927345770741667092,301050571432061099081241899,301049538324314381729174864,3451289536070116275738864310340555964646139115923978865039662067783148,29856974723800339592247008747099630,29856974723799454220641849069540848,3644650234838854613822638233074,980083670035276188008869594834051577026035,134471443490243762224105332146567265596027457279477,9024387428850178427128082408408835087739501991895963276798,3109815400085126236027799541247]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 528417573976735695145895542767257443830335868025565058416434466583120893012977585007064543738347349615773283337505719908590262126171953509938026513828416876045709860266220769025716952125943007773931000703609965299431094918267998443324209191839166634883382185068024895770617080402815001298539462811910961443737731245340911495220305686661952417865530325353314113753798914564367726775312817846595110033381132044012717838381468641545949715705593905395634413843708030014643034976922656205940644167254525817559996425785771606352262548297249413048528856606051485513452868014505534415475843710674214442045290609337662179198395716182438234265037391728616646876553630342045213851864407125104690957776716003843631787897892889787785831418367554645039896973312243016837291755263421962136629134046860436196810329782458078906163121448424977388428837739923211763160794906197362116255411375875146566829557271840923806750023317202359567887210260909168817111547602437779021118696534614659800759614696547574842578911467417961483125751165669165841202843389947759494242964749848996650111181533375690420020217936147859945248576999048572702073987969994873003035774401213202914349744332211254777452018990703212531648739025035887838640682828319499640443837655753907445938347590363705399844723404008486349129884171006863870591610627364723887725796938965966120230466714093489939560187698910981245186837146769359278921621106485735014872712200077990855967791500623497025335861612570375457074240771958569602657303165170876692040582769876317978075209992430244094854467570524847946574187340472681866030839213205305016540651741437135654608905270342235505422557798840190601333104525166505003992721009063751012002623515703271818474989408496219649163926582617492303331686010470256963518712024627585368641081005302629672190854904929627029104161462076876245579227867160159609485297418706791297718183553019695717859865350104307577194230342154302998791129318167209882182236169696369984587967051185676713189183281834760460016397313199384262597301581784157564289731445911670495825550347961403650148271849920752233557051758964759622640559281446898918712658609752017447682646028374661224770610770787939041383337556993299493972937200144542781815090158522051808755302290860633701008946864697950242704754984207427777626300543155199043655028997833079149617198284452665341232600763254449427693716135266839593653994905386374520534626343376319818714213809974991535140023420980367180459653857961803888746339819465530706765520293864215962735216479250398123616181170616877825540486712982474488238899626402396071143835454737387861108245712877437382043806990980281898123632496828573606029899263127320479708115878890938787735270032729166573601339288272386295309030067823510312494329851813768819974104726630111126190943724217032559093546220674347895579122527995423004543334711552994180003299279393925609998617386535951139886181514826861373678284608833367633921510702977184601394103958714859162160177719282662182746573779916448212943100703148682664868624009959624599240758063468038686803569090610329554290349428157486661979249176365113339260038106528484939114652443285335182204449934802355560276201243899892090298703833444431644618906997186570508315198742738793785187465197599015932561908800568062880661157975919601560201997759612288349038430852728488195740782650161311367479570040743211319400)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [165508034338052766886113233477268280834,3466385661141185776982508377603,24015403058946036005546125238113807,3783299521305122741461758973464,2466271568626570575566047319577,2436534410725430145571917633050,605605138215811729024260395722906867061332725054847738527765272091,295010370147117773816501789,2535592586705838537842411214366,2535602256193555731454431827488,11419337386788614432134642862816273566355035685,170161711725256063610437223693365679654,169496773129572119229395399161459381799,421299992196047126992669876175558614590523829925083522980858074667,78429725772089539681106878219762538032,980081014338009270775059137010055346525745,3892301097835224281330818881074,3852687016578092112534046905907,3971529260349488618924362831412,4040853910519472292437958465077,3922011666748075786047642539574,3971529268319490997043607508535,4011143349576623165840379483704,3852687024548094490653291583033,3892301105805226659450063558202,3931915179092356450127590856251,33102675257948502351716419676804668,980083673118519399100934949865848626615869,119639607239563780586154025749323388478,14604444243108451408133887284713023,1053656457583983062156214042146859813224137335150679616,980083674092193914413082402358827340207681,3922011669256616802887417861698,8028959799020063963227816162058742427321308740,302266581756288501004998213,156867889700095795934810904444203832903,274453169950479382833894984,25962752060549764244564007510251082,8028823669456971748105579980835895673098540620,28558900526089675608296524681811534,2109703727635435256167126373968,2139382853850607218198875575891,2228553225847157128277437027924,8028959800350995721043191734187253642077345366,1257883702847407272653900191319,2466273990020326920764349257304,309522645683327902709421657,2535609513881012426525422098010,162184315222353895374032518914072778331,309522645737393088470423132,1393966072005891241042884659340017000912478,27156904261108635735648,29856974723800339790458168908748387,309522645611279106643564132,302264663042668083249223270,696981374102753636903678039636835883292265,28558900509164714169729298610034285,290176585582277488735950446,374784271350003903954622072,696981374102753636903678039636835883816570,85080733578840224238141605506566133373,3179184781838457049551477839487,22068380863841420196011771655820930,297428959638095574791591559,2337507670653596706383847397000,308312833789489389597857417,37635645818847963879056,309522645052753585059632787,25962752060549764262578406019602068,270820635972375050818721429,3763492480381408787072150279831,3931915180125698449996263855769,29856974723799454256633254908499610,3451292825271131220574118788533183305004142251250530046683674842011323,15543241089980931815438351564272953884721382337535803348513431475275109112262883055311,696967412583883564673603673563082477541195,28272990839433059681492571097324921482011845294711920092445790577936865100,475120244689819433395427154,170161873984513550158314836370124314455,23071520215852607802088293852009195960848728046386485076617971350691144506428917421916,69429356923607605838908818579094889520676170504031,304686055790147560249497440,417994316804513206088731955899079861186269085269003257813289342847,478748793378398744574007204,231611678267659982157999046686617653316050504995523685516621357661052009224173,231611678267659982157999046686617697944766149866436615496873679166437038790647,10705599165010132163709562612806899975832737785,3990476939028661943224770936648566511482898599581728118769247166011391]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1306785434801678459910815855102977664668916310001661900323358698665027418187794294795793921674594108219695047467807798254554645026726858051229174527961734410080075898477231600114479743363824390648014481034198856209703443175065896353225365171471918089072169834776827610237133316319672861923464497408583326636368999350730331322133456651937947971241767900919710813074450880117633550424047641602980998088842905176695828923379428623767845864996147614796450793442243940984375963792745076127385256715848983096455787668418089577375306311855801874669543221377651320235945256691730442329342095284376122765030148800780720452735850149797036510880368794860219828815925874311273438038962063745071683792203925392456438289638414511657258394804310672954168909048677073025863037178802918859483345570772725582834529051872988729359004509577541640454027173372650065572233567335266370934697987994137463717227867262101081616447546903195049441764833722110185352101426084531821366758849898448078946218174961719112944152342685284018274363420523783463835475618859345479727205055968386862917877673249019945392842586687332374744693865563636618394736149084017558149698827941671590697573198498479135123920433600917617880810748673907521328842353510481775000897665516796530204186674897796798842427845301719491267318741620617514416904001970855717805292184996137281840232517174003695771319645720458705863840376896191825260812394371173813491801539445473957233762988823241234942546729037763463102545636807967909817183046579523694513879645029875631022567984577439079815570814892567914375390289306378313531226661566444947166891043567453394704652557194227793286547385910494899458144790013218598429406610282047154593131561122685044425527909623172095839430132090974905487673765507972753690166346550206269087999055438476639917185437649497659499435712631718824273858607693263054537239725691662092239220790153616612929659809337711880396687007253582037828635278234388181147929028111784818085123129150241227635068477066948473134130341455281979950806968962211296667448908289186557312125643577671932140602358518020938933502653224406302243130073159383158116710545885141433248348676011286159454695335349037746103929358501960493731051775676604845217253318549847862986339539400779554618031219370424286013953288399630278963320133127670853270384111060475703148932358065010152873707942048350235765806665871997178120575024942946786663524144379982711118730384127944303685778219789467862816641314270758994916253079503341004195389916290468806326154004447818623785261060713964465125059917212918246268863374494517819997811408936181247960406420668624170314868720556252926793892433222451299623169803953152779725259473499002723980086597189165963935240090545816419870194375071685450832414413002375954475895828977810928445387685013125810186282857399734649615074747255392141325518747660952867905836853119785832784755837046023534793888717341177178471931299627716098468020065673942373411160507040710776571017644278883119827249232872562440375958529888945688172128484766954228860284091771423172238170953955348692034451536593360043513105148067311173148209509479490741944901878124934337626095904495666237928074624431821154265817700150599970887179371577808599494447954)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3451282952243983479708418945768738587439763274228032786331909060073499,30992789678531565876379096182626334,252571494337902819915676777259990652971,37486918606071883733049,1355806588779701384794107236609800497928334,28272909938191856179157418462478754673282090297643021717406914586644617363,33650104057087244507284,6228744399351635067749735684890759471324843312663359527090,5351937790272387957969875736453922538466018959702955259213397318834358,229800991148307357305981067863123904183783025704935818302223032541962267039945,231611678213721988273567233830820052312699551786100121385769883087312598112463,5493098633173570617333246810197975971296229535993379985624,37105514005934346951409064146724824773801590489600461804053860349976811752,5709682307680071572554312752280462412087302377,24015472387221949565587707439225066,2831152786759022763764488982537085976539278163012835656756547355688570862205868271,33059159596418252708111,93547479525074178317825485650444866063782276372754,70000501406166491033352383327917438535232997711626276065076900876427015079606472745797187609323411765,257527470606111626542815542,2582556510424140182004445919539566062820077259767233394742880479700917897002671389026740295517004738592352944832719395160,1393962083348110575891291743380833532778845,127330170300713669071379789187745871604145410964530696070405602090762455497150937058023885,15543233679286889181543470197960451193813762971266767719346915807132522851831171553781,15118215569039693103922046010759015622308287960633822836300442126923395680817538275839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10238078120219977984289686683000483091539356892059326866683046830946934670340469668050702484012797568569565778583961937564098575325685742131777815016200683335509412509418071132282024209373875151090480033224320222805490257379936494919794970718611326175604790112771516467222010993860307329386257024722291340364785768128967902205651226018277330216944013990430713656469278393828571371467941907644922748953082846166105854829658360045497601239776659505855704970272618866689497031854638159616138242210922937820929967657565818557947112123289802382053469646686942411435433072807132734304535620266915596508102771536691793611461184012310203323928967895291773658906483766569042021572597523867103105944181294074786939033533257962090174840862316806620203698644409322794834362555894164565227943446347254034215551283426143197675991521740933588589718089930665225965301439880582202849537630253646168520256329744319425585526406069498145821735755949113243451033797965915881877652396815184873067023634666803051879885552286293448097028944822867731516114744806349119175219372618815099572843382546430897096314052671236659423150344001093861615217201898216625390551315081747165428219060315571384167215549566898787393259876845515042181715491409834055296905433619805950953669834431889515581980306141809855810712688935746901672205509232696015200181117231311960930937659288197798350812193280926055156413581066775883162248295924899746848825762142390828367745128098871076570569823167755549851269930311547715874008094818270140494920217381190508030226083892312705266473656372930901008670012739649964580625452401984026456999306787850447504329447831778648505883013985180091410145107858959387874228250577437564573684954389556562911606553274013003000287165551045411677719468449231253157611348648589326832843571136491476852492553674426591292913482600670235738906236465806815001068071877717854036862673221863818059025186929453941593049618113827014398726438714768686037485938005299677804265950024237331453930813025734477140720363517371618403749763199761670148929715816755655953769785263931932426706749872694709538268298863927727341320202033802969802173685449316642404358936439065825523851534732293030777712292654997965150306958466776720111357894637555447966655317334463213672872753379220224779892296512659921405381699003923824907607010902569224353208468727068187108762256759915580924477943236714072320484715427798331440891815642829972603342001349749568592847914984942574550430949850838310169916457951520269067713242978194541402715467584810122756326711919569605710564486512071471352240350525065141466220583634369537389599522629874745426995231913727495571963700897067508264061421576675728764544891296206459628832237188096681253656731363612840512057334885778776102920683282103810407919007429471635155543486108908600917997524650004410565421678869996877660314973860531301577198687552)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [31436548886215157979870,2337507670653596726175056698079,1393958760278249887178221021078019966638870,119639607239567407363612869636847508247,22716853391916786698027702912457496,72450228210301701258760147431847205658,37783526016212301486889,170161387127405333454988196913304181546,30830500685095894815801069962926892,301053965632928879660014383,2535592584787088897419703753520,2535609512109836822241314642738,309522645521220304209156915,421299992195954339176719011811087699047864338548731607135569615668,421299992196062092769436144621441020323210844663204799730098150197,421299992196026174905197100351323246564762009291713735531921972022,421299992196044133837316622486382133443986426977459267631010061111,309522645737428272843037496,499298908349729660140624697,20771653705709708188312410881923898,2535609513881066546688106076987,301054999191141112865397564,1257880076069948437562737531709,10385802025136883935279261779663678,10304702158946406058651975116921663,10142413171556249846133802480868160,980081014338009246594919431254381796039489,10385831735697826784416854743259970,93547211872572327642749285959817182651664222001987,83086648671663730686843616574586755908,83086648671663730686843616574586231621,345599705414919770967344846501109127995517353883402790131414472129952497834822,2466261898843615301426419997512,1257898212762012445133373872970,85079029856433517054833878403169950539,1393962083348219529121415898305214637808462,81853548186593037870064481060550849173017295067983,487105507549843049660506679121996498493004444508642962140358187861,3763488853160777663870545042262,3783299521305032704646066969432,29856974740725743986920746115439452,307093723817714255209831262,3451282942601178239618333159462361995262242380313609752227835238718430,2347397886880185222362035788767,8028883572447777348163918006918061929118505955,29856974740725743986942751649831908,10385831787687245000189298854501349,309522350427358332196887527,231612120100727841629642782376111503851418751736247773724712089967569417837554,3109852884902137712962876283891,3451287890564381854283787721071287179684284340579691824203896431352820,696982702600533162113296851814684260572150,203426575065352089714969269430066415885672294493603207337472336510844214133514394573249535]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 52504100513118108697396225940747457536513479167460578241552919127519990189042292805096129354631032073244279809364743584354823450765307823858744161733288212770326585531588786165963850313196224719419984768781940204675782282495630996210275283678785164412597056411767846329401766261327545592939651696621229861527161025352659145642110745129265774910239088426662804362097584881515073071683956017707561903981657047981620712036361484244489456822080221476818839881422776572885131839051356379560296692125256420479180740768157363033792810255783986929088467976866058337569137523154370797954508897138925690800292780085515026799515566232629396866093433850395172696766037915294382293544642413592892447531430003989509907977384433457079294278818777003289082717895518998112092239300421427234034046684827531319169161179432241597631512364070921088954901767077926827463425431137857334066898027406628565245251046819228990625394549714625753775685073276716640718260784571362236805837458401250713050971051838104517558058803844627372520047405443355189220479602351305378544333196127784296356034165781209079360153847028244333033259635907322577772725436858610777315487276580890369587179275482642315248273843763604548500958944870541096207633984063408383799967458005973776982826127601794886994975916953430867848327508798578832871994635119881979622188218886592416907958665823935231057489553070293230384441831468957330053791817575791032905501151668347363684325804598058569590016426681403117418413551607851196390563893393082073998936353209913469760202505187508556038595995994993251610947251241830306234316331504471213267991474721389140142754987023355341047239860602616438696544185255560017620719283444200837732098042488815741579503018277816915211959100647277571015453133197138041400498552032735510505439977948084174137714265961924428666427587161672947881932686742058849781120808853307690165811862289353481223808243111739381995857417434210383884298060768661239818297172810794079496439964534715701480990554849566591956954658383286335679711282493211052238520408879843836209930254244398940688428682102586138276512226223024327068063282624391979575653328244524532282398762786635878135991417571298868360617194429671478084150875180883918342644251952328411390563948479417075653367790189526031090381542830325850154050384321870908530581367197349101045755260528463872809480149926482976809431849560541827329263018187338030337734566697771314293202740239934511555936031765885109100268813151088013991637027118812023797429411656882993387567807424537277599993174267883794101621271718089534297692766367431265943854630180142969995784627266743671523575606905794496158425236408611399073733938404678158397595043511435677295920380708027124442270393729455843642183548670240252131362347191772761720839063563085527192908671872529315790693129732409113232542447932250282616783680965972087965013250035284012347499367438706170238503054418746849395875997463938129247446390506019751713386392461746886341545385407600468668929970828984725181856087515464775870745499205046529945807501926046649669)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [24339961226686310358480019850042469,309521760131525973862292583,1257898212318335824243342089327,2228543553112470649139099868273,29856974723800339592255804840254582,3783299521305122776650426031224,24339961177118580614634365438303353,302266581756288502347177089,37634672962157171809411,270830672514492581113633925,31288920815652421901448,309522350535479910310222985,25475964284228668315058909844970634,309522350373271147880815760,24339961226686310160317237124537489,29856974723799011120373950611496082,276877220794718876200475798,379619974628471217819819165,388082455365773622042762398,308310325320554328553397410,1017791214227927064858658581561290757905919002899258539,29856974723799454148540266781777075,19797890041791246993900453969009846,9318111703201818168067327029581457112657714336704495000764,279289906697023172663286978,3109856503562993133414639049924,23204007592447390921342438517284042,469074434423568045751540939,691536856232048340511687632346929394359500,766335836433808616182557345210467535183934344572706001,24015403004543193405104728184102098,1611755414727234872059421899379363935591636,379621450331966111025306840,721437044320872346754351728844747337042811954776022235,212686865177167964631703080961911332061,212686865038518680231740483573186862302,421299187329245390578409809501359060573659154129217764521680346335,459410260233473144847768800,25962722369331634563323470496046306,3451289536068939175488733615942655515926985889645831910747878339157221,304684285785520988619185382,217631442927400348351372519,290170534095326230542195944,19148377512299782606586272462281961,291377689027459181368974570,276870578975884460879650027,291386101679582481231518956,291377689027525152066641133,291386101247236917003951342,291386101787668872288410863,421299992195954339176719011811087293290622319997307350583520566512,421299992196062092769436144621440614565968826111780543178049101042,217629819253587690757954803,421299992196044133837316622486381727686744408426035011078961011956,276870578975950431577316597,167502525477800362327216208232658148599,475134411356838901529582844,470298708078380384830758141,484805817913755934927232254,479970114635297418228407551,149555999829077729825333609159741283584,2268127411962270485089831230723,35422018535405177445636,19554471367620743226769858444532999,170160738060650326442151328040518819080,119639119877353050294051464213141003529,479970114761437799071751434,156867484368849014840744787823725780235,2347397886879320513623946042636,86239034614556544972368269259655918724974080597261,2495990595001978371716375026959,21251820216580740259091,158193547942265614282571129765062122772,2525695109101831875173613772054,24339485793635942417332294083845403,3109777922941762106782305295644,25962752094399687247816815367068957,1393958759223435822679073894143108028833056,14604345177679506323814398453488929,119639120253723091192005128578155027746,119639120253723091191716871813724249379,119639120253723091192041192567600127268,473925486438058561535352102,479970115536131707408882983,470298708979214674011233576,493268299623959019535342889,478761189788583469438868778,484805818886656615312399659,470298709051281065215925549,475134412329739581914750254,4040853913323791790981007416623,14604384796597057030252070629940528,493268300002325158835133746,15700704717397437425795406731171307157810322740,14604384811106233513545798992403765,478761190094797453211082038,119640661944673836107468955099709119799,73926408473609830203156786587106447318501049779384210473393464,119638795695526335664981796457906740537,42187464039907198604412212707654922851015139589786699396102127190916504890,119640824184120654511830176707556908348,7258437686411187672943908662523412997157954776525034790206,119639607239563780586081959359192440127,119637822040838621346220003854601297218,119639688319679757180272311075300056387,9023872559355032224036898346397819536156438084612626095428,939916554071118103948391357557735611235260207234620741,8337314552662296838611057027649214567274958956988335267143,24015492190628864552934718363147595,119639120313164770425167710380952001868,356659681935439531588853069,696970071039894946382862043457019874254158,3922011667781435754128893975888,3109834742898240070094595464530,119639607219756739662440036171584511316,252571818539477336479229078406765649238,301057655846588688633404760,37783526058001260551514,2347385801311392010981060582747,295012731564574978445974876,25962752021863400093065534578924893,309522350427393520863944030,4169501750285561473739338227040,119639120115053255052928951709216152930,2535592586705766480248910159220,170160170024411479084550455333515566454,170161387127454904431178901731231276423,2535609513290716693142194068873,443702341019759223372389770,2139382857244862179753859849611,160188606930036808615903450410161413522,3451282952443771846406670980621778744519582762889432988945658745757140,7258437695181357435166019059988558196922393756950349356504,3783299521305050683868794789337,24339961177118580614623372737945050,309520579431856258723257820,93547479546857567524520502967971803501451269512672,85080734083975371739830841334800850401,278084522940494466478906850,278084522940494462720810467,278084522940494470773874148,278084522940494467552648677,33945864616759575322086,36750202129710532730343,304675871025422751275326952,2466261898843615301418098499049,2387027691404276323179166309866,309522645737445873887747563,37634672962161467301356,3451287890564381854283787721071283855884108214296155162983503519587821,276876482852898336198139374,301058836402119036642303471,280504588657459513487662576,3763488853160849721467804196337,170161387127412587452645770055130947058,4090307440055771812398194138611,3109856504005696967994166812148,3763492480381408760679576804853,3486192698523052831414101712374,85080896313541645765783302704748043767,85079273245348761317871070309357362680,134466179594243419227209799978903594116416489922041,1372178029771351357195844559624349263764987,156867727846904408840717657774124080637,119639120283450577096040603219749117438,301058836456188620181380607]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 530328713323098073128168432287984410300173215504407920174006549996909640172361879262440018308666380544331714856356578397903129820763572043414134000715824428643476421165489961262922813777615826304720833419890030820125013812675420115236461199687285281675349986413742327280818739431621855128078574765111118901892727738009799654245879589401764760166173176505139106079602661876200834712382433270847779184198818221288063239059893730381169301121902750917043346747864734603075600847550527528775762611059358846100366014698821321712420638083046418180329064589997091299310776457772856402782588996976010550560053187032857950233526448036776838273467415796251506351290691666349679323855115247384317335968819784698743675291379435661377939813777728533281507708654547879564188847044031528848640096898894148941057049238788413064823794032498320513448255848659410616995496038331395411501176816905776596324004797261773538134987605535890146668674949123212417908329133863564024396336748519862241403429868909709477198012328842136629415581300866187711122352162179585991643697488521649698034467381751855127717641891111432972611825888116720786659442470343508643112158116219163684884334270942235560373588081828194281310869930992364619303243142772051947312600038853702517179638847541143319539143039557141823694220427866717677360999235661700488697363103279595845593908668075746292622666107123156090708889931066503907795537599487162404846669416996517598135692702830153337417155412602528451585717509784740205450569883780062979072547046090378319390393022973562739708019110898063193487112405114768758451674095029911033117227291688797914126157539603952253197585431734068166143572289276970914568007555038879551312559639692072246700621788996683733925594091910779892051874726393776747863106142826921984785945047409001668222510653953356346967802665869730079831152387404938445163348684055395538413209375548457856290260539369162941025658047646141164890763410650501908777798815108652095676586481804814213570127305868599768811344508168838586602648070006800874951995302978488284990653319189553644341635841253128359787905181078368155451210932657993057314936946039140315912995360841674918520828545753257481903808840660092634051941091206480101911284665918030165900968083035299454938537489712222403270428955468699985687612992073773587621879979673505830498063502373179063563000190557434940664865370295491227682729238058181705960873521193909148895540657322941988545775379610372260434072203953467829773855927848714328039302947145531867507154530402748703221092003467591470606543940300692118676002488641498813245422905583381360772797670896318505360913472489237007952391618632096211826639281773840445767743940871154194545879101032241551890682400282447262511079393980548541786831221691090682341252897768568930191108789162952899659328377656695411501067702993592069166089660193688288720299242751089644245173144424815669783240630503669375280760016696669969099702531388368846632948647523117327442845718503714847390916037919368533203578959572077653382333121707607150983207200307227630281820783759000008056344561223879906597830145888842618104370936305747601831021041068019707529678763936651073900671607933105699400811126722344391939872247091260631818648576326068726819706212311343228149544734904211548538050867517507200010347264931162863853119726697372916224081976952634430053403308412790463371348820909430724566798276244561802515824751949307467516617462574881217010270043398408788706169039706828788449577945918030735916446336945475312891740641746111156106686130788707600521242796895657681228487665717110358619735678231053686363942523936794090594882351536692756509022265833018796069298598757933055452043655916496309868805)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28272909865788852138953385242092613011210322469918568123465893788691766789,170161873984532892823800628470615776774,9367750259542456594457484172249357658348510410592102587926,10304583255039596334212659381968412,10142323978210678118726260724506143,2773053392567967126222205525536,13381971624003563297959823989270695592199364132,83085918386032233683047832667863653925,8028959789715305525463303916193490386182708798,301055737060904061247462975,301056622792790606660214336,2990994923619346664105025150530,1238076662218841188254977269316,119640824134617561378415914568775605830,309518217960325056939204167,73927781817140661808843170131221896592254237865013519802441288,119638795695565026456928368549215477322,13203641920893782702312004390577990345501220431,3783299521305122719464814517841,18600585601120942587113599606697196462533647962,20771653708129330714983746105253469,20771604168764290551527236701265505,170161387157173929478673328357999517283,59461121563004161000416587464248405895824246324138891737701990,2109667457499627529466780720744,33945864616759575322219,170161468257109038321079407763691937393,421299187329245390578409809501359060573659154424419721694802124405,36750364191114240073338,3763488851832612072969928613499,1143451118226271461732616456207450883895642740445814397,4129915476241084129444900544128,109625200910156179237421476558472503722410695106177,305893801954967175353212552,24339961197672090489566136931360393,2931576218994883743416842460811,309521760077504773130821260,301056327482821820817907341,34536232493508411924110,20771693319792293485995141113716371,766340221563206829940380081576651560629752609010785942,3169280050826692269940902633112,291386101481424097627217562,170161387127454905612310954405000781478,20771693319792292819444797902823082,305892768648985102408883885,301058098604442268523437742,2278051484458298896977053228719,305893211515041628571705008,2317690958323325834957080370865,84416120086082913803342902408424955571,10527225905097234493697298493610341610898759349,309522645683363088961085110,170161387157184810844229622550520012472,25962128094038380723412692691295929,1355847134777426868172242540457850650107583,2535592584787124941598073855681,2317700629729882789380047380162,2971186667128732985179490131651,170161873954813875598752621976419442372,421299992196071072235495905688970058005581034954653309227593146055,27499873920593741633197370447501888136279942798398541607540340934522576613,200722352643885458023158853704145477351,3109815400085126236027799707370,301056475002731206907928300,392927456595944798034730733,276875449727126210991496942,28272909865788852138953385242092613011210484848095670433065061488426000145,20203726411631174452468222910930708,406213244093423620266139447,119638795794606275704812615153998110522,231611677620542276722306131903222685787836956489597675421375357198673839955913,301056917940763957074206667,82030447142046044494821460023536445122319442295089862957290377596299925910097549271247574950688137172,15543196617676370196769973847861142210388460829360074657093257892913541321556390879189,301056475002658631892738006,119640743054501585079697766795395407831,307100217990371321048604634,170161387176995478250344712988931006427,1393966071681323238697856935909828979204065,20771653702081897495618817416110054,165508440015973535340555447333453176813,304675872178458608581353454,35421946477810069807087,1393962083753946955408824675698275864158192,304684727534383497521799153,291386101679666078475231219,170160738060637027225117898991862161396,11240887867728256740350239982470165299008544758,282921849910733841001750520,20771653709336484908488986455580665,301056475146855191076806650,19148892559436278196873799185080317,22068024277871707647563658317733887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 97916559690474631761198898037749841065310353937373237439358526104797666224721166812545389477133426941962661579515995046829329316880854741943752995324830361056297734963883544304841952147200458186988587428502343684202575973112645414187673115567574753580566861054645227849018909901330165628039424623533608498934961639247376325525565240815348875181246628345882465271599734841477425590241299369548048646999173908842333939568934426510716054696763387238627512994546639154759470917697907331575366828787643560147156716188281617250551299767024038264001569302771816650591178901900221495818442875960707444692470106732531482078493347105014885161518861100075165757923555563840838647097947024666075420513157944600868984803090853155304567117422079573130074440557420415677362839030590784144193592987844913680775591873830177537154208733681227637287122912482364425907840119621873139611540412133824384623463780571195269037707311045781071254828949099853452680963572068524273103849633076855281612999646345329189290025356494424488474382605365344544916999327612429906174785339906155424723505220590843555457443471393950350914246572527397440213184801399871081623480577770171300664975345798069381092789063595077403471789965892689687304695804281085404579494407530898729286152603384555892490709916871789861428961081198997330428465100820314505072030630467014957148696218658883837922627148956560318544710138299546898754830469724190163237980285725847769040704715497873789452834082527099342272273467040253103037671217254191475503511295005329832283258321040652672221243864178408465458366894236746605921133723064711726129938346386950071941133865054826731402766030020493772100819971832877907596355713157934656373843087793683178747608622293181808509559319203564847649715956912983544932246841794507501247391305968450652820015879689900586210024136711657120461872613912519135827208270917225416978489054857709632078793164055103853805599423473460287934648789915578364790594490432864490387462895939230400637894077500317406330484110039444338353323795118757837875652459050803281465940847904614881632174772603482058093918041983907188935782820288027539397621567421078550336456125019149910572791675271789787762446396651310986340198949016404420391869773118618816905614431135174256146040466750678961089013668231780514044796444460503855262168584919452179095436312784147143988354099956704318562421671845418547951501694473599586143992923593932071365009300843016721946404447530960667752566608233527433269056193297360066994363633096164740349410446187105313874658415461026656323802479929310507232928934990480864232199589171902096549670674637314268279476283242924754202574523531754551243047779601420298502237525891167577043572307046373932763878869552696749857976594437827028112153247415207733134720866142303634063419024195651883083367981963378523302325449330624099305993262860896203141686182527071041476902244555434965215254476153643012528195751271292075783521027412418878646533114685932072644341342286299759181061912556239662943464786720834153528659294660634052100644114614315222732598793287796561520774806930337334759277801254439994567086469271625200516595791194610132379293778117990251000254)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [27009276309303088259073,10225349062298208865003276054349812237267266033227853340675,1393966071681343026392572740669633851957254,20528284579370858365524943883083787,217630557339549835571372044,766340952447857189173187933344796138440320840860573713,24015403015424706445376279420248083,60264590564177183714506628990236846786982923311926515472375832,1393962083591657975272223380793104237469724,23042055352555133149195526585753633,152877447324839575794140386457785344034,162184477570773288781391480480136306724,3451282942601178239618333159473251030841413504517931589115097768042549,22068380863841272622072378266525754,217629966953473944232960066,170161387127459741757716760327357866055,51428123599943099117362122543513226364390630908723881240207436,11419364609377075542526579774432926898887204942,1897362868479044659675752954461179927862979715986630068738349221468562126422712409,25962742190879372964783418978607194,231612340956637268205804652780312542950206710340845055338912477832283455529055,3451282952444581078883324476761006580631199786401056163370834274328808,119636685988198192765951584224516645097,13471261718412845546559947063283918494025326828,15543196621292001737619622219732843240534956819594031100119650575319462873177065922836,3855733150836561124330255913529277687788148271636832406878766745526552,35450820520069784995583916132206577332709800265648665173627710178239226151,15543196618579560330693082173741937512889815318820265659817914103557330972913561280841,20771653705711036353817548248719709,20771653702081897045190669925753196,28272909946426611094217935081363975757851093746801817106370570587414503882,28272909946426611094217935081363975757850525730282969341582922457623601654,28272909946426611094217935081363975757850525730389355699206777356556739068,447613398296745719808542295760217728717741810699053146388350247423]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 134081283298507949647828034763133862550590670079640370491970573353287827973286130541153178532920446433441155978472146801443655589050006468256908455239355148500796751683245026017176254978100449758993169765100654792352728335014759532289247812432822924526247162643917500680541317150841611913607382527920383140962970079092924973954256011131322490682919455478866044885375594864126868395748894849769671206786564416833817489510530599373662692841113122898185725614874758106475246734144340613200997375932724521616739752456243974032142429507964071690388188872934897617176668297418810976567719769593594802390308910348181256671348253841377777652098939804116773190795976729101711055428481749719810629797049967444678755010601570055964407118112448130161725800287179137135100165490086731252503431150350859059627288862626520118843564733838861154702605049345664477704677359122088099029791180795979696543348188735899320213984291932501180458093173073768536116120826477434955279408883017064373843564970401209073821728637875383538132585469809100007537166264558929035703994830956423254788380648987536887631810108275241890575924104236198723839348231486587203103347118046132574183739549428244499598582695133817137740451294969950597397555564966880903329322704227720312499577496427177533450809610861782942004290679249420504346052922244217754574415792227650434867215152163705680802443317581157200093511924649370013625170505583599182046629711432754596883304527922258967069292205906495886161275280819562099603534788441284979279560742424686624750494853106518218033607123324024179691894646498772107139483123301894931210507076779410007336008220541280383461958285399155722407352179004904856903228499249690800591661751515328092169824539390417621565427498928929814342926005166143562118465262820360813716438698197231613053778327821584022583851035206621808060622287776446393645621465453530929547622697899986731035506280565674349683967456579947862836688510456853597682077610838236423489385203436322343397353541630135922889942850380503200250815561445640800661669415393600825280145736019490657293953900619409567010580881025621916559069471086329243866488981307724957702932996866017590834797678064396117136723270749324382644948204124060877347577413997009507708500803497265651383355700827105425840822694665622359667121260684977455206761427538621176868177765780099850008939583109993877151600749487781364215214116125242639976654804868825308879884847966624469951477069635787996500104175609644013363784141791306792946606125089011412465262359574894752948183177126953255451464780996619350959108329678727551889084243132716306641074003986359490373730728692874852717529953392498322406937558341824896878909050425636310107253799414081473813657333655393510864043671096075745706322122608165801148421968653164250852264537487985258808921888364174322967847915078439046446872325984716570629729686944131445055888287664756932409987319896764437032317188662359894537726265742546070600380385348934)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [84416120086082913803378940003683934857,25962128094038380723412692422664859,25680714168521618989864,3763492480381408793662777598762,1393962083348150193603753643089386331054896,282921259470808294220243761,35049261689694742664409618054456116,244588336937365125875562251695423988533,980088326714816570821528714149400421573430,308312834077754950122185529,28272990844371380079867146466100224027280289639651987919620484998468772803,5709671412662073766546101329695450004703847366,170161387176978552846058154229652661191,19797969284462788960418717689586632,1143524201604303783503110860870282769578806524834161610,1238076657496366618994812560331,1355837829613103192037472345572503488963533,1101546943280643578043688669994619723313124962929353678,257527765808060001152541647,119638795794613529259568120559997658064,286549216926648186575397842,217632771273007667896263635,301056917940689172029907924,308311357419375963055727573,308311358338121282155586518,421299992195915426695402052727374940899099175483542976035206505431,305893211514958047434384344,421299188138415009507896780949444568682421938876745358721657643993,20771713132876665075915589043233754,19960248367123705070286678087312347,20528096412485771782812580540195804,275661652219459536560628701,20771653708127116943477329549206494,20771713137704694328684462357488607,170161386622324588500373142149191574496,20771693327044076849701484754510817,2287990063621350798596215808994,20771693272636364290821229549069283,20771713129249887617071701519115236,305893211316799663830082533,766340221563206821964687578399092231909749457289651174,766340952447857187843148601554393778643306126578951143,15543196615862039090162432361346931550559459976269749078429352820422884121494211044328,301056917670473194387678185,165507709819502735237403775741032276970,20771693327044077426245818195256301,20771713137714435128307309790143474,886039756775882286148270719444237699900698339301729267,28272990839423416876252481011538587876848625581118902048252011485886456826,288967659726609860668204028,28272990844371380079867146466100224027280289639729360057573588798283228159]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 53246440371751128523468057850177112058664588535224140930428783132500139422025700187230966186718757427091597374346341678526128898061076019268724707200520608894974718035551741732644157307840097096613586993438482925156895493993539819918411193793035962979256806275882217388850299337685523899155290355043085075612041333606324914461686352012321387498696630647538696146382984508365327361097270502438562555203645742891619064987920245585572567391355750890567107072473067775948824289625693170969471773655077369603861652397531512102312432816524227604056289339284773218378971791632658651774045885676202633753946506529287236282374189289499056863483720227032005860676554932248972896129025999483464420733837154447156151692845185952476017363921865117326724931896950722176603690944079692943417998905318361832380344036405806031844286493641994477904247723665621112830774685199434928407497210420672213816879405628055991862585134419134216562748549546312094056712044517652332138481146622808502032037084604096491927342476406520498866261789257112370151305628276455277897267296804226129900545922078727280629540912897933563179738960029565885690249771061396403534775651752922669575561319053354715400031036077497488077159301458187440135302287934660558806207666932558641194821512506709354408319888956229321026530365086098296772098982953887909763546597612620436302231426377215795905933010031018950149391447256899852312545557392435145616252990997816630389503381480283922849324957341425017257526279308201887596006190958357179014666835713944224913594915200886658026546037852531712284159059119740251442963866360965433872545787338539008289050228779992021018474439204588765690188842914251441713889549495393311917784385212597959205117096297368490990517353884665808519465354340312965756160608544890863000269498122183939830593738802495245543068737188022747181754971581834027904373125166721172441949072518466220710372621594438613084303233706712983538075702025959616055871332678927663932310189280418147762481846396475366559523524249048657803049956250398791867318213153220182003748983326349414193207256584477864149711885953723450585667272039502861051201038152203204658909870257003643044760638061509814720374616699040715102546382610040403897395057247749269323247935130230868376812348789601355653766494415369354553016739599215121163002367862180907101830113712178495364058955650578267068629094177222453195200905244087293660367085755625676807922250348800670765209951262417426023521664520771158255566507361967944592520482172965005539733444835611153657698956239300245297557443593460441418643122212248536073717720496889140252118021683342764954226409523052090493908171068490136175549088574834383765913767858383161387498881929740249326144399159979922154598252781433484164181089264609549714929171145200667805059850732346184716426875270698073205607234895179218423896408460192408590654005606524737768759434196143397419413517541280949863978373815806171598342658447547845299110042482873767781331504560)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1339504273648138630558268017710315574273032,24340129601038615233457583826248781,421300393930426491443104759030619082999953999329035261446035121234,4278474325141597772667568858195,20771693301656339489889092732855380,93547390327541225785480797438860161699198271104086,127330231038771091847156394691317434818617713023979579008475498818835550500705739189036124,213351479175073726508293563716667057247,168165922333020800203563437954111775843,9367358125867207164518142637072200617679968248669205570678,10884048715314893733949464787974219755716748499,51428123453277025217091041198896349780670903094503816083842354,3451282942601178239618333159435132092395746952672348506535588457817397,3451282942601178239618333159435132092395747001030266788888288079160678,28272909865788852138953385242092602101571547065221541265469446537226790301,3624840776063483376188650923427,145066526902484306280973218471725972477254178579879,197455296617095470492805065375843469029998021317415365318698644030851112835353024114795949,279810931466726422837532047846871836081,2773092081736095763897082095027,34791903837925602432268892324578359895748815925435489012589351647022146340455648920360174260522523719498691327286841694561778,12283131524088597063934081278618370084045348738887501326189313311699041523507729511043651668321791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1826549835672426389075349919575145937326729154270270760360379094426718078358768822938532962073937284223965212665421828354141486090786741441783793315661768252382275733409967234276105349745824289432655694933720103451431074348037213125193352916444196127993300169084535581618847994556767018745156619486173315200693828763038963554299425297823888307448343033441691376590423130251313350418597204615144866192376841334695348707427965560308557605120671759043670021694859025042736932834975231628541550745747517447257857837849192393586788027268033959066935781040530007469392256054444971148751995102712776815952283528015149550791915605719054252422402828286166305911144511190711239221405440031185436568446622359139160851184594401335071595038083191001121706844341000122331060657868651666705980254864468930309099900561409001080721440315190896916316852025068859470278416002781189619449913559899778331377512827671131112283163303715655292101903100091751323212308402646264621662497377712824883209433148465186099702303602402155812393617063553820169887888307748606159184368410229719311532089856992735694949047645160926868245056891725674440695229939176331302651358598081965869353114054022443207052100798106095512140816375191234208091322551992152239950888436293883080597200386776777122581192501214744134489904741684826258274363097076701556063882200833830835046664108079010583965293501837052643374950695236373166941130510628711485836695571172357518363399936546091975279875334695644637220901926072263484825053745114886971839047489428958530437093335264859295825991241085664341764386923006401708767580711819121968167760001344147176691082147693387359545444409235688461414302698429268224969036986046676465783252642474040015610886729941366067802670025738868224979019220099535083143320408195661038884975627329485566987102351393441828985822447844957569253376888947898392419986508068788022594579929296084978047680104064319081837210712768536924764790072050797850017695864380398066334597220560636305270261538420985164427287444890736809332163706626794425937297176985833927221267632467262196113278874379947615964102583398758081539758972138891519450272560882018273896287770444517241154719827633739624995407922924351292101666469052830608215628674642976178548727138113183435605080775039319725574100062687723442437576741721576720567909170578418439863562936530618020088662381018202638616006165298987989497833294266907673704515852420497130790476019125561874318730064709281965896300073894199929621915154332856076097140431901339693814769886821758005404665383520940120072549960923247062235802003560524076273050576892485991504100681667832341044300996148652938042518911892947974526206845474059165154104453637883481180348500485091015620129298702871397469781305886430777357649958117955004159420024685589972526475533862167863035905998855988569340951311599853158728647436891742242792377994810128954)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [943036443149642437829037420351751981814169298117495145539912676008161867832063370119261171438256585778696,470670550639318458860963769441986832438135903657468947841839343330,1897362863067482330909131832551199509840479138269551542654777279096044334363748306,2931567749578026538715784062937,4697656368541509331849702552412328922931242585687851626020513321965639758029090941072588989778941753317042156,95700764171939869022149598943021578652479515655477250991001452259268500692092190635261180536364410870,180784175798904427588505267738562013175,332939804484016450440037645844363528754588490330101858175403321250490266298364,114741170455249391530046013270018061115658871154687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 927566327471658868541841759456902835485400774845875596921542479352485770931678477767491471880402741648036328867223936362170444557164857168360290254879336511325765993232503275147539993519719689455686071240739309485636470304046138913047486877883802683342960903974614309458931187240251230145831204703378982758745416831252636226522754452021752060105225682508606026189298500350408253486896876159340641215211907746712978946996659918308756465732866440397981578950920993089368803433003740343312742595254177783884158285461787266251362180622033804380191289852602939271409672211376023836126786882716046821926256863390509753222004928590542499927374755466921173576199749594218025167141649659684548069236839128807846231733520469144993930948456104202713531967512206734448745550855937498467445564809136210601598038928931917667641885092355546325222574016462716689856598600214719770944422685989440522092007925640780848860124567488678635513540802620674155628174347172264070918997460688796943543277938482625346930041837205571150161068144982574056556386319409520951703627717547712333364993262110167694446623220292556297104698481680455123945922842736373410495525806363597116710394717121807801388057554082229759009816973412840910477420249013527064895144577973397711595858054074658547685448412794324062794326411544387594394066323602293385626094808107530206754156828459158452315045594341651534584225534349529226516802477713765365809694250056509119109245090904679180571278347902581955356248420736901404613990279927298514457598272079004267870754198093364905459551352530111335455121116389609147165049082636658086345756117934005530943181237317358312331760478030144950636554742497922634150363506600667933412489973832054462051946921398259912959023630008411808799705073357932456596251514857579706487853750430353341147710439724631564226168386434772366346528183654702115316879077785104959705532758679107512260370134561764769897727768419854263373098825931593318455621220817764581285434630848700526962096821920256135137752262313004083425113007302517174484522414346658570497184576272686577932742649369874392601330373825340981854050251176175537377578468181394879746500287520829110191859951791830060278040357121586436442093289889092555945443808799349981161610532465977291573013850107124126415218064486493785309023614597257482304183752561711058841426760678847611483580530810647892429265053056196605292980830898645722097322095182306859395800648655668249500598700295058802116368744733864508789392365831097565032949602660893887848800415607738737458417068807431940971267943009567465175195128213003546319792901928608696245798356786526200440034627962142551564233610512359371269192428195455494443617016423353218004262239810548379615341280362010451674997023775682741752016186820149132105977521296837701813110511335135176)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [26043881732821378235887833511897133,939916553937297299203595413662275059618215505367803994,15543196574248815254807607972259426384247294435391667163627896477992079504747965458658,24340010744287881575528233089509604,3109858921414632362676747086055,1548274671880545671858586107115636151620055736310817238791038229364531061500464471110027585776,189998847860081165596832790491699051102010851691705338061964820900388013235409154409801977,20771653705709264727787329902225660,2831156405261811429894792500096260265159348399637155126526825556882708027226827005,3486193909219849949115162044671,87771980294601450796299278369720201206371512541645986636520357732537817533253252077601361091967789403,7871435912624508239747207536052707124804547825696949184876,309521760131563356987107693,20771653708127116943552114593507696,18662085013551253514825269851597169,696982703330798934585419044165379387533684,696972068289363150149536958678749095799158,7699796404007886927187143003466719207976470009655019317623,1355834502892180939287141138574051548735866,51428221703602957360278570889572136283401668300113326653090171,231612341010570318947846983747626542774988618512808694903584966410685620988287,170161711725241557238471635275001506177,20771653705702476253851226115549572,217629080518966488152975750,6532547092783742595047277257451734144943063554042709460718454995391707187260427221831561965492706748193352082,1897362866601230383650846583002100897333626040042045760056326355431447031712721342,1377615235427587841609164650696579143576002,1355828521285070284467880022610201395472837,745379362091958671335894006630196799510091499765672421,1307961390987371303975641252674754919762777896218813553595701734560865725764568606522323185806790153973037246069699929184808992763513324960819711]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 341739541866362826070519612581929125542804178634680080578736671524912268838420350996545544819432661115112763434084902371642314871754939830485344935993467111494223594980916261814978834043015370563805315555386306790970318935802922964351602607662919142940587981736037348364492753428048192844708784922097359998884873889845840097338561870256553869728196316339605083696624143333908141717958149278214835684879688554516834640598124635148902119578075883927584200677544066294718278051348014842185657811357420741407397334556332696999496118212275827076341815412502611306317110209711478288312415410814033527537665827309831471332728285927243921455334741526065303123123320169261140504531921430072838912201114011101681419797099745612476258681899788480958522579221362682747522261849255262336636175478718742256622737979256295869747740699052411261618815388347869987141204322472675079560968425260182826673078561346074937646061559564165439564393289081764627642456943899075715787323580170886953651098877277501725868871589006931624946674433773748132091078993867861069779036123196307127292764408238217234831506265342773739763815759812158017900787708342692398383707594283976537607714199711571999508853163501222815976621338894645409183773781843780782944648080363516964552008444943853525688378310556644359541968377535036581970176106430962504044830849126025494756703080779560337961577138783416223865705771944849897948069382463757970231166671616805608145802448109637083031611106119884086544266205544550494819718406227790985084942087021626182506576737045238640593907663874324392159203908175450296949382313853809208712312356014075447725762220034918058122822234047181589321785974336105568376390817848835434259959285801924043573153047615714654362001946520933999834907155047019245678584499300849978337913762961594775297996435281469422411007338138677607035489717390714833986605298120066785805246735871140995127983338953192112580564871212551697917766687374072452857336395832769471127337735775081693780213322960569039015197477025003951991694507792013419512912859865004140473682088872202167158143924370007242272322546903226461186237212556047038323510809175483200545329487116607202273383561948907241280356532889568809046807374295081177285972560886000000055047196211763645606277512927924615253045648238439860504496435253905778816271544136974993910041002361300529476759736736871105552213911933040505044660761341879534326032791432385419268580112968937388560063116439383745772771952865742557427123492645589268242309669443040851490719919788952570556285142015520546265962712305752466190568398849636052965818406343813595421131214505352885103058106162554114243947368245032841227886426368721534509293021019071755940397153819756911722760283890556504150104055208205177375285300562798619322805013102180936948341969095864051635428663228367708801149393667307645032603503419564941789685)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [421299187329245390578409809501358898017348042996218137621015341934,421299188138415009507896780949444568682436445986580734271754120050,10013482320131935623964030094639123324676591899975759355391989373282639460065502149082271705869240,3451289536068939175489829876040471066262765261296249748223658909019135]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 391628833155914133326676764268671971830139093176339085407569116155571051569788279377895080785998169202857294398694393055029688560032401019336659234580323967930663880474232026242768120120499237110424549065892793471067619375707331540326292630607194555966813212282478328994837497857933957142148264257933048403305101757444252831347044522374525464355938406914394009609382669526900314814474101742269184148747124676601362275831365481200842466509814055678299687468143253995549571741723162041839638593596530485637036222295726432826689318490252943278252860606817394588661893291875600254250449928937147820480165807686031555820844450857238717250836029144033753959140058315107794701312437236091398172535111804228818395089592421629212771133517775449568518055655943621514539355374264764742503368642884828750365062238035105378221373508735109556359115968213200390777424323258170149888835964446682175787570336383619941000868059509049479439823643586886793417099067883169057715368871879004327514193331224381980024522771370127208275282803483680332832915708999289958139601530288878557039683349493635435098286321002217634942561557278517191769129291208489787941090031518726365894240801397696395483725000954280848909495827163140987863441549169356329978785031991666456381731243233553740398445653842059483891073716134609836355939588539749411614572050222937826950108643775261735773104584435908984484138788582399824944340436692946749341483448131257669225314723155442723322837597493562809467020029979725192902686005076169752272755369813072102340126715364824583758492450170868758431617685657418493665659900337782333081339473087283475743437748590173547104203978132755090047742649231640303782209289425891177181302931928542174662815232632689597924021914135367836188703077826229856934338106784562645762542373330483247516772461743399555706170443021697391306391396041045727421171012910839701725177073222364039697589336187067995609102027911238864812517763648042250329398854876704442322239443057391078068796358670872333944890600669591069440919524812322558025041502722006731779134893543602098657980360885758186961623710241158342989402217223508774781039097326718768263476316074928770409434716313284284000763295672608739866380161079393323624546184630531960858534521962498227474440262935981407853465405449809254336112741258370062414113493238266141815477856425347123777082702746266266776870346482043546511861788681714265927539276366940731600136414085139743319283317847283786256616212989873784036159582117768606064012795083365075265729602196378133684323149181154042411190525387218539238775145169691224741567809185615128707645540936964055291773085376688378424122621030891847077821701666480812100605023742156914450217678211642277337710572952939818176061537863914768000700248564414025303197)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51428123453277025217091041198896349851997821599672116744334353,421299187329245390578409809501358897868761388359023295016228662290,421299187329245390578409809501358898264864723344439161946899524672,51428123453277025217091041199464366299518077532289593668578579,51428123453277025217091041198896349780670903094503816083844376,2535602256783293033884809833753,10304583307029899939650846805994779,15543196574248815254807607972259426394478341201719659116656151217042756429091976817948,28272909865788852138953385242092602100905959392825864277440687149514272031,231611677620542276722306131903222596410610982601336793158716794637903389830465,3451282942601178239618333159435132092557827997568861582915472169676098,421299187329245390578409809501358897720171106058871840991284866371,3451282942601178239618333159435132089961382424005064758009025910254916,2831116609351526887992185747624305193793171549584108557527795552342580341574511941,23192507263807708266431985644538308147553661334199000776835431465862143628581799243078,28272909865788852138953385242092602102235187348996698893212325412754206024,284080741820157080750586525984679616554653833197683447285564968339772883447113,2831116609351526887992185747624305193793171549584838654948885255272456810262736203,10480729481251991621395671255003940735887383954476915653024177867281062552231115429976741382499664,28272909865788852138953385242092602102898097307562546034579646267698195846,421299187329245390578409809501358898274768243658722204146092486036,51428123453277025217091041198896349780670312744641464951418261,231611677620542276722306131903222596426964478446631043378819915579850623036863,64247833726946233131129875061335441346001952439847195106815734238055239471748954347501077015787104406758218854735771927264745098234648141595887274634707,114021158382377802399078336215260129904532378787237777640688184932382009331912738460775746204970528255]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 18236459925208932938819584180728801025192429849037332560475108980980877672180505409364709826344848688572208304189857247025347608914598410766858136737714063769275463614047543565720212655195113738072515409572448191124906403920519815038406383058205490313821930437415283752215889394052801838691878221384610648220722416133044458901957833493402946837212685795276506540624675212986474340239804866884819101242830516527066921053764762565361219925764491347731187409820673165967346908190141848679578979263418739542332302106153597672275455752598258491669534627738791980564403630619200921297483342372101442684276782180714816127526263748210351486850434767854627907781784084634581707636342942624528616094634556168805182053643483520131538876016931948815615657081029238978205739473457905782139428376691136618462687417125127691066594831976951513164639540802096248487093423343083311859612362706543411950529965629267061411746770190774449918720975260507237024317591083505776127109543505569050986017150404068004598707828756514359811979130436697451894745689440898765090181900855929570352307880641861289698821981103182885686298058638524461070690390249826627336525840151826698790276441009678070281030990162508530851951692091947146588922537613268515288454992861052453032702309956001547962858849188840372752280938136259208407189116481617556879099928149877031385947232457273593099001726315709226416674276186871335580774698252337746902711697986961306254115671433806128358051482349523519363315893830071126184178223991099920621774602888470356126461664561361699232879463854882879367158633198927291012135485566409182957126340351901101856861447719508318186707301412371142880881140046162000237796836696826476825871118096246789329806451984272653903861791918852610253351331810103740740939072922948494751308735437643516224491000442265860886031751429298564519972456354761937643347380152284864337610235378375022691603760732109619595328241468870764462300123071917678353610158734058519329522001533158678017246070018141339721204429692575181312703016715368502466470457859350950447375900445672662131469249640787558296920586082745114739966324889603832828404554630036267498816155923603169250109612958022208878358707987275688955176827377939117843994312835094621503661064044052166452749092140649346557312130865771258969587651234639314363885489357501278087934539369139461034360356597798193620473046059214502038423425345708173490527822695241601573893477568916860422925171004142245423441362729588371366407804509722555220033019276130440623745744980665277146039974888889820788323640039509651536187745239865533367391978318641652392874095953594547127365252275737999612178487736168277796186288585920629578260804852437353728169097214472773402689336320993971656833351026103281154063468290159032351611306833642450738054662195632322768143597567722868106631317099916312837352824575669020412250281179955279485415813664070341592098603572696477012866504467354357501)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277847101230105617320683740099652072835731536211116076646]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 103 s15 11776 (Replay.Compact.unpack 103 11776 50376673750302943440282247624765378447734388563981985541578295598800444545724886039959105860970294869683260689189482626092333873896120719436257579682656211594736090425284348191850319100993622279086768490684917000263885245709213437067599136424451269258124753481218748387524121230859282386675412485132297503793037233099345137762106622674157327252913710717796101352592237699708204080729607477705694285019573241582235535549674704587088219818304036588521854378121349993226559774578937058686000867584910831485188542045131448669406861133821983182685981)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207098926471726947192986851940899776863024301920305524244480 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 11878
  rw [show get s16 11878 = 116696714934482728207098926471726947192986851940899776863024301920305524244480 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have bit6 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h13.mp (eq.mp u))
  have choices : ∀ i : Nat, (116696714934482728207098926471726947192986851940899776863024301920305524244480 : Nat).testBit i → i=41 ∨ i=52 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=157 ∨ i=168 ∨ i=180 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207098926471726947192986851940899776863024301920305524244480 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207098926471726947192986851940899776863024301920305524244480 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207098926471726947192986851940899776863024301920305524244480 : Nat).testBit i.val → i.val=41 ∨ i.val=52 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=157 ∨ i.val=168 ∨ i.val=180 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
